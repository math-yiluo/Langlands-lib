import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLTwist
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexGLTranspose
import Langlands.Representation.Archimedean.RealStandardHermitianDual
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof
import Langlands.Representation.Archimedean.RealInducedSwapArithmetic
import Langlands.Representation.Archimedean.RealRankZeroStandardModule
import Langlands.Representation.Archimedean.TransposePairingProof
import Langlands.Representation.Archimedean.RealReverseTwist
import Langlands.Representation.Archimedean.RealUnlinkedSwapReduction

/-! # Inverse transpose for bounded real Hilbert GL parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.KFiniteDual
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet
open RealContragredient RealReverseTwist
open scoped _root_.Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ} {ds : List RealBlock}

local notation "I" => matrixModel ℝ n
local notation "K" => unitaryCompact ℝ n
local notation "U" => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- An inverse character on a real line and the conjugate of the inverse
character on an induced plane, retaining the original weight sign. -/
def realPositiveDual : RealBlock → RealBlock
  | .character c => .character c.inverse
  | .induced d => .induced d.inverse.conj

theorem realPositiveDual_exponent (d : RealBlock) :
    realBlockExponent (realPositiveDual d) = -realBlockExponent d := by
  cases d <;> rfl

theorem realRank_positiveDual (ds : List RealBlock) :
    realRank (ds.map realPositiveDual) = realRank ds := by
  have h : RealBlock.rank ∘ realPositiveDual = RealBlock.rank := by
    funext d
    cases d <;> rfl
  rw [realRank, List.map_map, h]
  rfl

theorem IsBoundedReal.positiveDual (h : IsBoundedReal ds) :
    IsBoundedReal (ds.map realPositiveDual) := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  rw [realPositiveDual_exponent, h c hc, neg_zero]

private theorem positions : ∀ (ds : List RealBlock) (p : ℕ),
    realPositionCharacter (ds.map dualBlock) p =
      realPositionCharacter (ds.map realPositiveDual) p
  | [], _ => rfl
  | .character _ :: _, 0 => rfl
  | .character _ :: ds, p + 1 => positions ds p
  | .induced d :: _, 0 => by
    funext z
    change realInducedFirstCharacter d.inverse z = realInducedFirstCharacter d.inverse.conj z
    simp [realInducedFirstCharacter, ComplexCharacterData.conj]
  | .induced d :: _, 1 => by
    funext z
    change realInducedSecondCharacter d.inverse z = realInducedSecondCharacter d.inverse.conj z
    simp [realInducedSecondCharacter, ComplexCharacterData.conj]
  | .induced _ :: ds, p + 2 => positions ds p

private theorem weights : ∀ (ds : List RealBlock) (p : ℕ),
    (realInducedBlockAt (ds.map dualBlock) p).map (fun d => |d.weight|) =
      (realInducedBlockAt (ds.map realPositiveDual) p).map (fun d => |d.weight|)
  | [], _ => rfl
  | .character _ :: _, 0 => rfl
  | .character _ :: ds, p + 1 => weights ds p
  | .induced d :: _, 0 => by
    change some |d.inverse.weight| = some |-d.inverse.weight|
    rw [abs_neg]
  | .induced _ :: _, 1 => rfl
  | .induced _ :: ds, p + 2 => weights ds p

theorem standardModule_realPositiveDual (n : ℕ) (ds : List RealBlock) :
    realStandardModule n (ds.map dualBlock) = realStandardModule n (ds.map realPositiveDual) :=
  RealInducedSwapArithmetic.standardModule_eq_of_absolute_weights n (positions ds) (weights ds)

section Pairing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {σ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A nonzero transpose pairing identifies the inverse-transpose module
with the compact-finite contragredient of an irreducible admissible module. -/
theorem realTransposeFiniteDual (hg : IsRealGKModule n ρ σ)
    (hi : IsIrreducibleGKModule ρ σ) (ha : IsAdmissibleGKModule ρ)
    (hp : HasNonzeroTransposeGKPairing ℝ n ρ σ) :
    ∃ T : V ≃ₗ[ℂ] kDual ρ,
      (∀ (k : U) v, T (ρ k v) = kDualRep ρ k (T v)) ∧
      ∀ X v, T (σ X v) = dualLie hg (complexifiedMatrixLieIota ℝ n X) (T v) := by
  obtain ⟨B, ⟨hK, hX⟩, hB⟩ := hp
  have hk (k : U) (v : V) : B (ρ k v) = ρ.dual k (B v) := by
    ext x
    have h := hK k v (ρ k⁻¹ x)
    rw [compactIota_real, Representation.self_inv_apply] at h
    exact h
  let S := B.intertwiningMap_of_isIntertwiningMap _ _ hk
  let T : V →ₗ[ℂ] kDual ρ :=
    B.codRestrict _ fun v => FiniteVectors.IsFiniteVector.map S (hg.1 v)
  have hT (k : U) (v : V) : T (ρ k v) = kDualRep ρ k (T v) := Subtype.ext (hk k v)
  have hL (X) (v : V) : T (σ X v) = dualLie hg (complexifiedMatrixLieIota ℝ n X) (T v) := by
    apply Subtype.ext
    ext w
    exact eq_neg_of_add_eq_zero_left (hX X v w)
  have hne : T ≠ 0 := by
    intro he
    apply hB
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (LinearMap.congr_fun he v)
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine (hi.2 (LinearMap.ker T) ?_ ?_).resolve_right (fun hh => hne (LinearMap.ker_eq_top.mp hh))
    · intro k v hv
      rw [LinearMap.mem_ker, hT, LinearMap.mem_ker.mp hv, map_zero]
    · intro X v hv
      rw [LinearMap.mem_ker, hL, LinearMap.mem_ker.mp hv, map_zero]
  have hsurj : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    refine ((isIrreducible_kDual hg hi ha).2 (LinearMap.range T) ?_ ?_).resolve_left
      (fun hh => hne (LinearMap.range_eq_bot.mp hh))
    · rintro k _ ⟨v, rfl⟩
      exact ⟨ρ k v, hT k v⟩
    · rintro X _ ⟨v, rfl⟩
      refine ⟨σ (complexifiedMatrixLieIota ℝ n X) v, ?_⟩
      rw [hL, complexifiedMatrixLieIota_involutive]
  exact ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, hT, hL⟩

end Pairing

/-- Inverse transpose on real matrices with trivial scalar factor. -/
def realTranspose (n : ℕ) : BlockChange ℝ n where
  α := conjAut
  surj := fun g => ⟨conjAut g, conjAut_conjAut g⟩
  smooth := by
    have ht : ContMDiff (matrixModel ℝ n) (matrixModel ℝ n) ∞ (transposeGL (n := n)) := by
      apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      exact ((Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv :
        Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ).contDiff.contMDiff.comp
          Units.contMDiff_val
    exact ht.inv
  compact := fun hk => by rwa [conjAut_of_mem hk]
  χ := 1
  smoothχ := contMDiff_const
  norm := fun _ => norm_one
  trivial := fun _ => rfl

theorem realTranspose_onK (k : U) : (realTranspose n).onK k = k :=
  Subtype.ext (congrArg Units.val (conjAut_of_mem (k := Unitary.toUnits k) k.property))

theorem realTranspose_differential (X : M) :
    mfderiv I I (realTranspose n).α 1 X = -Xᵀ := by
  refine differential_of_exp _ (realTranspose n).smooth X (-Xᵀ) ?_
  intro t
  apply Units.ext
  change (NormedSpace.exp (-(t • X)))ᵀ = NormedSpace.exp (t • -Xᵀ)
  rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul, smul_neg]

private abbrev Std (n : ℕ) (xs : List RealBlock) :=
  kFiniteFunctions (realStandardModule n xs) (unitaryCompact ℝ n)

private theorem normalize_dual (n : ℕ) (ds : List RealBlock) :
    ∃ e : Std n (ds.map dualBlock) ≃ₗ[ℂ] Std n (ds.map realPositiveDual),
      (∀ (k : Matrix.unitaryGroup (Fin n) ℝ) v, realStandardRep n (ds.map realPositiveDual)
        k (e v) = e (realStandardRep n (ds.map dualBlock) k v)) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) v, realStandardLie n (ds.map realPositiveDual)
        ((1 : ℂ) ⊗ₜ[ℝ] X) (e v) = e (realStandardLie n (ds.map dualBlock) ((1 : ℂ) ⊗ₜ[ℝ] X) v) := by
  have eq : Std n (ds.map dualBlock) = Std n (ds.map realPositiveDual) := by
    unfold Std
    rw [standardModule_realPositiveDual]
  obtain ⟨e, he⟩ := exists_linearEquiv_coe_eq eq
  refine ⟨e, fun k v => Subtype.ext ?_, fun X v => Subtype.ext ?_⟩
  · rw [he, realStandardRep_apply_coe, realStandardRep_apply_coe, he]
  · rw [he, realStandardLie_one_tmul_apply_coe, realStandardLie_one_tmul_apply_coe, he]

theorem exists_realTransposeStandardEquiv (hn : n ≠ 0) (hr : realRank ds = n)
    (h : IsBoundedReal ds) :
    ∃ e : kFiniteFunctions (realStandardModule n ds) K ≃ₗ[ℂ]
        kFiniteFunctions (realStandardModule n (ds.map realPositiveDual)) K,
      (∀ (k : U) v, realStandardRep n (ds.map realPositiveDual) k (e v) =
        e (realStandardRep n ds k v)) ∧
      ∀ (X : M) v, realStandardLie n (ds.map realPositiveDual) ((1 : ℂ) ⊗ₜ[ℝ] X) (e v) =
        e (realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] (-Xᵀ)) v) := by
  have hi := realTemperedStandardIrreducible n ds hr fun x hx y hy =>
    (h x hx).trans (h y hy).symm
  have hg := isRealGKModule_realStandardModule n ds
  have ha := realStandardAdmissible n ds
  have hp : HasNonzeroTransposeGKPairing ℝ n (realStandardRep n ds) (realStandardLie n ds) := by
    cases n with
    | zero => contradiction
    | succ r => exact realTransposePairing r _ _ _ hg hi ha
  obtain ⟨T, hK, hL⟩ := realTransposeFiniteDual hg hi ha hp
  obtain ⟨A, hA⟩ := exists_realStandardDualFiniteDualEquiv hr hi
  obtain ⟨e, heK, heX⟩ := normalize_dual n ds
  refine ⟨(T.trans A.symm).trans e, ?_, ?_⟩
  · intro k v
    simp only [LinearEquiv.trans_apply, heK]
    apply congrArg e
    apply A.injective
    have hm := hA.map_realStandardRep k (A.symm (T v))
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm
    rw [hm, A.apply_symm_apply, hK]
  · intro X v
    simp only [LinearEquiv.trans_apply, heX]
    apply congrArg e
    apply A.injective
    have hm := hA.map_realStandardLie ((1 : ℂ) ⊗ₜ[ℝ] X) (A.symm (T v))
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm
    rw [hm, A.apply_symm_apply, hL, complexifiedMatrixLieIota_tmul, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_neg]

/-- For bounded real data inverse transpose dualizes every inducing block.
An induced plane uses the positive-weight representative of the inverse. -/
theorem IsRealHilbertParameter.transpose {π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ)}
    (h : IsRealHilbertParameter π ds) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    (hb : IsBoundedReal ds) :
    IsRealHilbertParameter ((realTranspose n).change π) (ds.map realPositiveDual) := by
  have hr : realRank ds = n := h.choose_spec.2.2.1
  by_cases hn : n = 0
  · subst hn
    have he : π.IsEquivalent ((realTranspose 0).change π) := by
      refine ⟨ContinuousLinearEquiv.refl ℂ π.Space, fun g v => ?_⟩
      change π.action g v = (1 : ℂ) • π.action (conjAut g) v
      rw [one_smul, Subsingleton.elim (conjAut g) g]
    have hds := RealRankZeroStandardModule.eq_nil_of_realRank_eq_zero ds hr
    subst ds
    exact h.of_isEquivalent he
  obtain ⟨e, heK, heX⟩ := exists_realTransposeStandardEquiv hn hr hb
  refine h.change hu hi _ ((realRank_positiveDual ds).trans hr) ?_ ?_ e ?_ ?_
  · rw [Langlands.Archimedean.IsRealLanglandsOrdered, List.pairwise_map]
    have hzero : ∀ d ∈ ds, realBlockExponent (realPositiveDual d) = 0 := by
      intro d hd
      rw [realPositiveDual_exponent, hb d hd, neg_zero]
    exact List.pairwise_of_forall_mem_list fun x hx y hy =>
      (hzero y hy).trans_le (hzero x hx).symm.le
  · intro d hd
    obtain ⟨x, hx, hxd⟩ := List.mem_map.mp hd
    cases x with
    | character => contradiction
    | induced c =>
      cases RealBlock.induced.inj hxd
      change 0 < - -c.weight
      rw [neg_neg]
      exact h.choose_spec.2.2.2.2.1 c hx
  · intro k v
    rw [realTranspose_onK]
    exact heK k v
  · intro X v
    have hc : Archimedean.rightDerivative I X (realTranspose n).χ 1 = 0 :=
      rightDerivative_trivial X
    rw [realTranspose_differential, hc, zero_smul, add_zero]
    exact heX X v

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
