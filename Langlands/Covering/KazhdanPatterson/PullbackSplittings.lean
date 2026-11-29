import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.Covering.KazhdanPatterson.DeterminantPadding
import Langlands.Covering.KazhdanPatterson.SplittingGerms

/-! # Transfer of splittings through determinant twists -/

namespace Langlands.KazhdanPatterson

open Filter Topology
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection range_inl_eq_ker_projection)
open scoped Topology

attribute [local instance] trivialCoefficientAction

section Subgroups

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
  (σ : CentralTwoCocycle G A) (τ : CentralTwoCocycle H A) (f : H →* G)
  {K : Subgroup H} {S : Subgroup G}

/-- Pull a splitting back when the two cocycles agree on the relevant subgroup. -/
def subgroupCocycleSplitting (hf : K ≤ S.comap f) (s : S →* σ.Extension)
    (hs : ∀ u : S, (s u).right = u.val) (hτ : ∀ g h : K, τ (g.val, h.val) = σ (f g.val, f h.val)) :
    {t : K →* τ.Extension // ∀ u : K, (t u).right = u.val} := by
  let fK : K →* S := (f.comp K.subtype).codRestrict S fun g => hf g.property
  refine ⟨{ toFun := fun g => ⟨(s (fK g)).left, g.val⟩, map_one' := ?_, map_mul' := ?_ },
    fun _ => rfl⟩
  · apply NormalizedTwoCocycle.Extension.ext
    · change (s (fK 1)).left = 1
      rw [map_one, map_one]
      rfl
    · rfl
  · intro g h
    apply NormalizedTwoCocycle.Extension.ext
    · change (s (fK (g * h))).left = (s (fK g)).left * (s (fK h)).left * τ (g.val, h.val)
      rw [map_mul fK, map_mul s, hτ]
      change (s (fK g)).left * (s (fK h)).left * σ ((s (fK g)).right, (s (fK h)).right) = _
      rw [hs, hs]
      rfl
    · rfl

end Subgroups

section Pullback

variable {R A : Type*} [CommRing R] [CommGroup A] {r m : ℕ}
  (σ : CentralTwoCocycle (SpecialLinearGroup (Fin m) R) A)
  (f : GeneralLinear r R →* SpecialLinearGroup (Fin m) R)
  (b : Rˣ →* Rˣ →* A) (c : ℤ)
  {K : Subgroup (GeneralLinear r R)} {S : Subgroup (SpecialLinearGroup (Fin m) R)}

/-- Pull a special-linear splitting back to a subgroup where the determinant twist is trivial. -/
def determinantTwistedPullbackSplitting
    (hf : K ≤ S.comap f) (s : S →* σ.Extension) (hs : ∀ u : S, (s u).right = u.val)
    (hb : ∀ g h : K, b (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1) :
    {t : K →* ((σ.pullback f).pointwiseMul (determinantTwist b c)).Extension //
      ∀ u : K, (t u).right = u.val} :=
  subgroupCocycleSplitting σ _ f hf s hs fun g h => by
    simp only [CentralTwoCocycle.pointwiseMul_apply, CentralTwoCocycle.pullback_apply,
      determinantTwist_apply, hb g h, one_zpow, mul_one]

/-- On integral matrices the tame unit–unit identity removes the determinant twist. -/
def integralTwistedPullbackSplitting (O : Subring R)
    (hf : GeneralLinearGroup.integralSubgroup (Fin r) O ≤ S.comap f)
    (s : S →* σ.Extension) (hs : ∀ u : S, (s u).right = u.val)
    (hb : ∀ a ∈ O.toSubmonoid.units, ∀ d ∈ O.toSubmonoid.units, b a d = 1) :
    {t : GeneralLinearGroup.integralSubgroup (Fin r) O →*
        ((σ.pullback f).pointwiseMul (determinantTwist b c)).Extension //
      ∀ u, (t u).right = u.val} :=
  determinantTwistedPullbackSplitting σ f b c hf s hs fun g h =>
    hb _ (determinant_mem_unitSubgroup O g.property) _ (determinant_mem_unitSubgroup O h.property)

end Pullback

section DeterminantEmbedding

variable {R : Type*} [CommRing R] {r : ℕ}

/-- With one appended exponent, the padding is the usual determinant embedding. -/
theorem determinantEmbedding_eq_singlePadding :
    determinantEmbedding (R := R) (r := r) =
      determinantPaddingEmbedding (fun _ : Fin 1 => (-1 : ℤ)) (by simp) := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  change (Matrix.fromBlocks g.val 0 0 (Matrix.scalar (Fin 1)
    ((GeneralLinear.determinant g)⁻¹ : Rˣ).val)).reindex finSumFinEquiv finSumFinEquiv =
    (Matrix.fromBlocks g.val 0 0 (Matrix.diagonal fun _ : Fin 1 =>
      ((GeneralLinear.determinant g ^ (-1 : ℤ) : Rˣ) : R))).reindex finSumFinEquiv finSumFinEquiv
  simp only [zpow_neg_one, Matrix.scalar]
  rfl

theorem continuous_determinantEmbedding [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (determinantEmbedding (R := R) (r := r)) := by
  rw [determinantEmbedding_eq_singlePadding]
  exact continuous_determinantPaddingEmbedding _ _

/-- Integral special linear matrices, viewed in the special linear group of the larger ring. -/
abbrev integralSpecialLinear (m : ℕ) (O : Subring R) : Subgroup (SpecialLinearGroup (Fin m) R) :=
  (GeneralLinearGroup.integralSubgroup (Fin m) O).comap Matrix.SpecialLinearGroup.toGL

theorem determinantEmbedding_mem_integral (O : Subring R)
    {g : GeneralLinear r R} (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin r) O) :
    determinantEmbedding g ∈ integralSpecialLinear (r + 1) O := by
  rw [determinantEmbedding_eq_singlePadding]
  exact determinantPaddingEmbedding_mem_integral _ _ O hg

variable {A : Type*} [CommGroup A]

/-- Pull back an integral special-linear splitting to the Kazhdan–Patterson cocycle. -/
def kpIntegralSplitting (O : Subring R)
    (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) R) A)
    (b : Rˣ →* Rˣ →* A) (c : ℤ)
    (s : integralSpecialLinear (r + 1) O →* σ.Extension)
    (hs : ∀ u : integralSpecialLinear (r + 1) O, (s u).right = u.val)
    (hb : ∀ a ∈ O.toSubmonoid.units, ∀ d ∈ O.toSubmonoid.units, b a d = 1) :
    {t : GeneralLinearGroup.integralSubgroup (Fin r) O →* (kpPullbackCocycle σ b c).Extension //
      ∀ u, (t u).right = u.val} :=
  integralTwistedPullbackSplitting (S := integralSpecialLinear (r + 1) O)
    σ determinantEmbedding b (c + 1) O
    (fun _ hg => determinantEmbedding_mem_integral O hg) s hs hb

end DeterminantEmbedding

/-- The subgroup of `e`-th powers is open if powers preserve the identity neighborhood filter. -/
def openPowerSubgroup {U : Type*} [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
    {e : ℕ} (h : PowerMapOpenAtOne U e) : OpenSubgroup U where
  toSubgroup := (powMonoidHom (α := U) e).range
  isOpen' := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    rw [← h]
    change ∀ᶠ a : U in 𝓝 1, a ^ e ∈ (powMonoidHom (α := U) e).range
    exact Eventually.of_forall fun a => ⟨a, rfl⟩

section Local

variable {F A : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CommGroup A]
  {r m : ℕ} (σ : CentralTwoCocycle (SpecialLinearGroup (Fin m) F) A)
  (f : GeneralLinear r F →* SpecialLinearGroup (Fin m) F) (hf : Continuous f)
  (b : Fˣ →* Fˣ →* A) (c : ℤ) (S : OpenSubgroup (SpecialLinearGroup (Fin m) F))
  (s : S →* σ.Extension) (hs : ∀ u : S, (s u).right = u.val)
  (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1)

/-- An open splitting of the special-linear cover induces an open splitting of any
determinant twist of its pullback, on a sufficiently small subgroup. -/
noncomputable def localTwistedPullbackSplitData :
    LocalSplitData (projection ((σ.pullback f).pointwiseMul (determinantTwist b c))) := by
  let τ : CentralTwoCocycle (GeneralLinear r F) A :=
    (σ.pullback f).pointwiseMul (determinantTwist b c)
  let P := openPowerSubgroup (powerMapOpenAtOne_units (F := F) (R := F) e he)
  let d := GeneralLinear.determinantContinuous (R := F) (n := r)
  let K := S.comap f hf ⊓ P.comap d.toMonoidHom d.continuous
  have hK : K.toSubgroup ≤ S.toSubgroup.comap f := inf_le_left
  have hb (g h : K) : b (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1 := by
    obtain ⟨a, ha⟩ : ∃ a : Fˣ, a ^ e = GeneralLinear.determinant g.val := g.property.2
    rw [← ha, map_pow, MonoidHom.pow_apply, hA]
  let t := determinantTwistedPullbackSplitting σ f b c hK s hs hb
  have hc : (projection τ).ker ≤ Subgroup.center τ.Extension := by
    rw [← range_inl_eq_ker_projection]
    rintro _ ⟨a, rfl⟩
    exact τ.inl_mem_center a
  have hk : ∀ x ∈ (projection τ).ker, x ^ e = 1 := by
    rw [← range_inl_eq_ker_projection]
    rintro _ ⟨a, rfl⟩
    rw [← map_pow, hA, map_one]
  exact LocalSplitData.ofPowerMapOpenAtOne (powerMapOpenAtOne_generalLinear r e he)
    hc hk K t.val t.property

end Local

/-- The local splitting and topology data for the usual Kazhdan–Patterson pullback. -/
noncomputable def kpLocalSplitData {F A : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [CommGroup A] {r : ℕ} (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
    (b : Fˣ →* Fˣ →* A) (c : ℤ) (S : OpenSubgroup (SpecialLinearGroup (Fin (r + 1)) F))
    (s : S →* σ.Extension) (hs : ∀ u : S, (s u).right = u.val)
    (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1) :
    LocalSplitData (projection (kpPullbackCocycle σ b c)) :=
  localTwistedPullbackSplitData σ determinantEmbedding continuous_determinantEmbedding b (c + 1)
    S s hs e he hA

end Langlands.KazhdanPatterson
