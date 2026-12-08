import Langlands.Representation.Archimedean.RealUnitaryHermitianParameterStatement
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof
import Langlands.Representation.Archimedean.RealStandardConstituentPermutation
import Langlands.Representation.Archimedean.RealCharacterInducedPushforward

/-!
# Hermitian symmetry of unitarizable real Langlands parameters

The uniqueness of the Langlands data of `GL_n(ℝ)` implies that the Langlands parameter of an
irreducible unitarizable `(𝔤𝔩_n(ℝ), O(n))`-module is stable under Hermitian duality up to order.
See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct Matrix ComplexConjugate MonoidAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean

universe uV

namespace RealUnitaryHermitianParameter

open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock realRank_map_dualBlock)
open ConstituentCompression Langlands.KFiniteDual

local notation:max "KF" n:max ds:max =>
  kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)

/-! ## The dual pairing of a real standard module -/

/-- The compact pairing of the standard module of `xs` with that of the dual blocks: it is
invariant under `O(n)`, the real matrices act skew-symmetrically, and it separates the vectors of
the dual-block module. -/
private theorem exists_dualPairing {n : ℕ} (xs : List RealBlock) (hn : realRank xs = n) :
    ∃ Q : KF n xs →ₗ[ℂ] KF n (xs.map dualBlock) →ₗ[ℂ] ℂ,
      (∀ (k : Matrix.unitaryGroup (Fin n) ℝ) f h,
        Q (realStandardRep n xs k f) (realStandardRep n (xs.map dualBlock) k h) = Q f h) ∧
      (∀ (X : Matrix (Fin n) (Fin n) ℝ) f h,
        Q (realStandardLie n xs (1 ⊗ₜ X) f) h +
          Q f (realStandardLie n (xs.map dualBlock) (1 ⊗ₜ X) h) = 0) ∧
      ∀ h, h ≠ 0 → ∃ f, Q f h ≠ 0 := by
  have hchain : RealTemperedForm.ChainData (n := n) 0 (xs.flatMap RealTemperedForm.repl) xs := by
    simpa using RealTemperedForm.chain (n := n) xs [] (by simpa using hn)
  obtain ⟨T, S, L, W, hTS, hSK, hTL, hL, -, hW⟩ := hchain
  obtain ⟨⟨hK, hLie⟩, hsep⟩ :=
    Langlands.Global.RankinSelbergGlobal.realStandardCompactDualPairing n xs hn T S L W hTS hSK
      hTL hL hW
  exact ⟨_, hK, hLie, hsep⟩

/-! ## Block-level identities -/

private theorem dualBlock_dualBlock (x : RealBlock) : dualBlock (dualBlock x) = x := by
  cases x with
  | character c => simp [dualBlock, RealCharacterData.inverse_inverse]
  | induced d => simp [dualBlock, ComplexCharacterData.inverse_inverse]

private theorem rank_realHermitianBlock (x : RealBlock) : (realHermitianBlock x).rank = x.rank := by
  cases x <;> rfl

private theorem realRank_map_realHermitianBlock (ds : List RealBlock) :
    realRank (ds.map realHermitianBlock) = realRank ds := by
  induction ds with
  | nil => rfl
  | cons x ds ih => simp only [List.map_cons, realRank_cons, rank_realHermitianBlock, ih]

private theorem realBlockExponent_realHermitianBlock (x : RealBlock) :
    realBlockExponent (realHermitianBlock x) = -realBlockExponent x := by
  cases x with
  | character c => exact realBlockExponent_hermitianDual (.character c)
  | induced d => exact ComplexUnitary.hermitianData_re d

private theorem positionCharacter_hermitianDual : ∀ (ds : List RealBlock) (p : ℕ),
    realPositionCharacter (ds.map realHermitianDualBlock) p =
      realPositionCharacter (ds.map realHermitianBlock) p
  | [], _ => rfl
  | .character _ :: _, 0 => rfl
  | .character _ :: ds, p + 1 => positionCharacter_hermitianDual ds p
  | .induced d :: _, 0 => by
      funext x
      simp [realHermitianDualBlock, realHermitianBlock, realBlockConjExponent, dualBlock,
        realPositionCharacter, realInducedFirstCharacter, ComplexCharacterData.inverse,
        characterOfParams, ComplexUnitary.hermitianData, complexCharacterDataInv,
        ComplexUnitary.conjugateData]
  | .induced d :: _, 1 => by
      funext x
      simp [realHermitianDualBlock, realHermitianBlock, realBlockConjExponent, dualBlock,
        realPositionCharacter, realInducedSecondCharacter, ComplexCharacterData.inverse,
        characterOfParams, ComplexUnitary.hermitianData, complexCharacterDataInv,
        ComplexUnitary.conjugateData]
  | .induced _ :: ds, p + 2 => positionCharacter_hermitianDual ds p

private theorem inducedBlockAt_hermitianDual : ∀ (ds : List RealBlock) (p : ℕ),
    (realInducedBlockAt (ds.map realHermitianDualBlock) p).map (fun d => |d.weight|) =
      (realInducedBlockAt (ds.map realHermitianBlock) p).map (fun d => |d.weight|)
  | [], _ => rfl
  | .character _ :: _, 0 => rfl
  | .character _ :: ds, p + 1 => inducedBlockAt_hermitianDual ds p
  | .induced d :: _, 0 => by
      simp [realHermitianDualBlock, realHermitianBlock, realBlockConjExponent, dualBlock,
        realInducedBlockAt, ComplexCharacterData.inverse, characterOfParams]
  | .induced _ :: _, 1 => rfl
  | .induced _ :: ds, p + 2 => inducedBlockAt_hermitianDual ds p

private theorem realStandardModule_hermitianDual (n : ℕ) (ds : List RealBlock) :
    realStandardModule n (ds.map realHermitianDualBlock) =
      realStandardModule n (ds.map realHermitianBlock) := by
  apply RealCharacterInducedPushforward.realStandardModule_congr
  · exact funext (positionCharacter_hermitianDual ds)
  · intro p d₀ hd₀
    have h := inducedBlockAt_hermitianDual ds p
    rw [hd₀, Option.map_some, eq_comm, Option.map_eq_some_iff] at h
    obtain ⟨d₁, hd₁, hw⟩ := h
    exact ⟨d₁, hd₁, hw⟩
  · intro p d₀ hd₀
    have h := inducedBlockAt_hermitianDual ds p
    rw [hd₀, Option.map_some, Option.map_eq_some_iff] at h
    obtain ⟨d₁, hd₁, hw⟩ := h
    exact ⟨d₁, hd₁, hw⟩

/-- Equal standard modules give a linear equivalence commuting with right translation and
right derivatives. -/
private theorem exists_equiv_of_realStandardModule_eq {n : ℕ} {xs ys : List RealBlock}
    (h : realStandardModule n xs = realStandardModule n ys) :
    ∃ e : KF n xs ≃ₗ[ℂ] KF n ys,
      (∀ (k : Matrix.unitaryGroup (Fin n) ℝ) f,
        e (realStandardRep n xs k f) = realStandardRep n ys k (e f)) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) f,
        e (realStandardLie n xs (1 ⊗ₜ X) f) = realStandardLie n ys (1 ⊗ₜ X) (e f) := by
  have hK : KF n xs = KF n ys := by rw [h]
  obtain ⟨e, he⟩ := exists_linearEquiv_coe_eq hK
  refine ⟨e, fun k f => Subtype.ext ?_, fun X f => Subtype.ext ?_⟩
  · rw [he, realStandardRep_apply_coe, realStandardRep_apply_coe, he]
  · rw [he, realStandardLie_one_tmul_apply_coe, realStandardLie_one_tmul_apply_coe, he]

/-- Conjugation of the dual-block model followed by the identification of induced weights
of opposite sign. -/
private theorem exists_conjugateEquiv_hermitian {n : ℕ} (ds : List RealBlock) :
    ∃ E : KF n (ds.map dualBlock) ≃ₗ⋆[ℂ] KF n (ds.map realHermitianBlock),
      ∀ i f, E (realStandardOperators n (ds.map dualBlock) i f) =
        realStandardOperators n (ds.map realHermitianBlock) i (E f) := by
  let xs := ds.map dualBlock
  have h : realStandardModule n (xs.map realBlockConjExponent) =
      realStandardModule n (ds.map realHermitianBlock) := by
    rw [show xs = ds.map dualBlock from rfl, List.map_map]
    exact realStandardModule_hermitianDual n ds
  obtain ⟨e, heK, heL⟩ := exists_equiv_of_realStandardModule_eq h
  let C := LinearEquiv.ofBijective (realStandardConjugation n xs)
    ⟨realStandardConjugation_injective n xs, realStandardConjugation_surjective n xs⟩
  refine ⟨C.trans e, fun i f => ?_⟩
  cases i with
  | inl k =>
    change e (realStandardConjugation n xs (realStandardRep n xs k f)) = _
    rw [realStandardConjugation_compact, heK]
    rfl
  | inr X =>
    change e (realStandardConjugation n xs (realStandardLie n xs (1 ⊗ₜ X) f)) = _
    rw [realStandardConjugation_lie, heL]
    rfl

/-! ## The Hermitian standard module contains the original constituent -/

/-- Equivariant conjugate-linear maps into a common space give a subquotient by taking the
preimage of the injective map's range. The two conjugate-linear maps give a linear quotient map. -/
private theorem constituent_of_semilinear {I M V D : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
    {L : I → Module.End ℂ M} {H : I → Module.End ℂ V} {T : I → Module.End ℂ D}
    (R : M →ₗ⋆[ℂ] D) (P : V →ₗ⋆[ℂ] D) (hPi : Function.Injective P)
    (hR : ∀ i f, R (L i f) = T i (R f)) (hP : ∀ i v, P (H i v) = T i (P v))
    (hRP : ∀ v, ∃ f, R f = P v) :
    IsOperatorConstituent L H := by
  let W := (LinearMap.range P).comap R
  let e := LinearEquiv.ofInjective P hPi
  have hW (i : I) (f : M) (hf : f ∈ W) : L i f ∈ W := by
    obtain ⟨v, hv⟩ := hf
    exact ⟨H i v, by rw [hR, hP, hv]⟩
  let q : W →ₗ[ℂ] V := e.symm.toLinearMap.comp
    ((R.comp W.subtype).codRestrict (LinearMap.range P) fun f => f.2)
  have hq (f : W) : P (q f) = R f :=
    congrArg Subtype.val (e.apply_symm_apply ⟨R f, f.2⟩)
  refine ⟨W, hW, q, ?_, ?_⟩
  · intro v
    obtain ⟨f, hf⟩ := hRP v
    exact ⟨⟨f, v, hf.symm⟩, hPi ((hq _).trans hf)⟩
  · intro i f
    apply hPi
    rw [hq, hP, hq]
    exact hR i f

/-- A unitarizable Langlands quotient also occurs as a constituent after taking the
Hermitian dual of its inducing blocks. -/
private theorem hermitian_constituent {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ds : List RealBlock} {A : KF n ds →ₗ[ℂ] V} (hr : realRank ds = n)
    (hgk : IsRealGKModule n ρ π) (hunit : IsRealUnitarizableGKModule n ρ π)
    (hAs : Function.Surjective A) (hA : IsRealStandardIntertwiner n ρ π ds A) :
    IsOperatorConstituent (realStandardOperators n (ds.map realHermitianBlock))
      (Sum.elim (fun k => ρ k) (fun X => π (1 ⊗ₜ X))) := by
  let xs := ds.map dualBlock
  have hdd : xs.map dualBlock = ds := by
    simp [xs, List.map_map, Function.comp_def, dualBlock_dualBlock]
  obtain ⟨Q, hQK, hQL, hQsep⟩ :
      ∃ Q : KF n xs →ₗ[ℂ] Module.Dual ℂ (KF n ds),
        (∀ (k : Matrix.unitaryGroup (Fin n) ℝ) f h,
          Q (realStandardRep n xs k f) (realStandardRep n ds k h) = Q f h) ∧
        (∀ (X : Matrix (Fin n) (Fin n) ℝ) f h,
          Q (realStandardLie n xs (1 ⊗ₜ X) f) h + Q f (realStandardLie n ds (1 ⊗ₜ X) h) = 0) ∧
        ∀ h, h ≠ 0 → ∃ f, Q f h ≠ 0 := by
    rw [← hdd]
    exact exists_dualPairing xs ((realRank_map_dualBlock ds).trans hr)
  obtain ⟨b, hb⟩ := hunit
  let ρd := realStandardRep n ds
  let πd := realStandardLie n ds
  let D := Sum.elim (fun k => ρd.dual k) (fun X => -(πd (1 ⊗ₜ X)).dualMap)
  let P : V →ₗ⋆[ℂ] Module.Dual ℂ (KF n ds) :=
    A.dualMap.comp ((kDual ρ).subtype.comp (b.toKFiniteDual hgk.1))
  have hPi : Function.Injective P := by
    intro v w h
    apply b.toKFiniteDual_injective hgk.1
    apply Subtype.ext
    ext y
    obtain ⟨f, rfl⟩ := hAs y
    exact LinearMap.congr_fun h f
  have hPK (k : Matrix.unitaryGroup (Fin n) ℝ) (v : V) :
      P (ρ k v) = ρd.dual k (P v) := by
    ext f
    change b.inner (ρ k v) (A f) = b.inner v (A (ρd k⁻¹ f))
    rw [hA.map_realStandardRep]
    exact LinearMap.congr_fun (b.dual_rightFunctional k v).symm (A f)
  have hPL (X : Matrix (Fin n) (Fin n) ℝ) (v : V) :
      P (π (1 ⊗ₜ X) v) = (-(πd (1 ⊗ₜ X)).dualMap) (P v) := by
    ext f
    change b.inner (π (1 ⊗ₜ X) v) (A f) = -b.inner v (A (πd (1 ⊗ₜ X) f))
    rw [hA.map_realStandardLie]
    exact eq_neg_of_add_eq_zero_left (hb X v (A f))
  have hQK' (k : Matrix.unitaryGroup (Fin n) ℝ) (f : KF n xs) :
      Q (realStandardRep n xs k f) = ρd.dual k (Q f) := by
    ext h
    have he := hQK k f (ρd k⁻¹ h)
    change Q (realStandardRep n xs k f) (ρd k (ρd k⁻¹ h)) = Q f (ρd k⁻¹ h) at he
    rwa [Representation.self_inv_apply] at he
  have hQL' (X : Matrix (Fin n) (Fin n) ℝ) (f : KF n xs) :
      Q (realStandardLie n xs (1 ⊗ₜ X) f) = (-(πd (1 ⊗ₜ X)).dualMap) (Q f) := by
    ext h
    exact eq_neg_of_add_eq_zero_left (hQL X f h)
  have hQ (i : Matrix.unitaryGroup (Fin n) ℝ ⊕ Matrix (Fin n) (Fin n) ℝ) (f : KF n xs) :
      Q (realStandardOperators n xs i f) = D i (Q f) := by
    cases i with
    | inl k => exact hQK' k f
    | inr X => exact hQL' X f
  have hgkd := isRealGKModule_realStandardModule n ds
  have : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℝ] ρd.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule hgkd.1 hgkd.2.1
  have hblock := finiteDimensional_block (ρ := ρd) hgkd.1 hgkd.2.1 (realStandardAdmissible n ds)
  let F : Subrepresentation ρd.dual :=
    { toSubmodule := LinearMap.range Q
      apply_mem_toSubmodule := by
        rintro k _ ⟨f, rfl⟩
        exact ⟨realStandardRep n xs k f, hQK' k f⟩ }
  have hF : ∀ w ∈ F, FiniteVectors.IsFiniteVector ρd.dual w := by
    rintro _ ⟨f, rfl⟩
    let S := Q.intertwiningMap_of_isIntertwiningMap _ _ hQK'
    exact ((isRealGKModule_realStandardModule n xs).1 f).map S
  have hsep : ∀ f : KF n ds, (∀ w ∈ F, w f = 0) → f = 0 := by
    intro f hh
    by_contra hf
    obtain ⟨g, hg⟩ := hQsep f hf
    exact hg (hh (Q g) ⟨g, rfl⟩)
  obtain ⟨E, hE⟩ := exists_conjugateEquiv_hermitian (n := n) ds
  let R := Q.comp E.symm.toLinearMap
  refine constituent_of_semilinear (T := D) R P hPi ?_ ?_ ?_
  · intro i g
    have h := hE i (E.symm g)
    rw [E.apply_symm_apply] at h
    have he := E.injective (h.trans (E.apply_symm_apply _).symm)
    change Q (E.symm (realStandardOperators n (ds.map realHermitianBlock) i g)) = _
    rw [← he]
    exact hQ i (E.symm g)
  · intro i v
    cases i with
    | inl k => exact hPK k v
    | inr X => exact hPL X v
  · intro v
    have hv : FiniteVectors.IsFiniteVector ρd.dual (P v) :=
      (hgk.1 v).map_conjugateLinear P hPK
    have hm := mem_of_separating hblock F hF hsep hv
    obtain ⟨f, hf⟩ := hm
    refine ⟨E f, ?_⟩
    change Q (E.symm (E f)) = P v
    rwa [E.symm_apply_apply]

/-! ## Comparison with the ordered parameter -/

private theorem exponentList_hermitian_reverse (ds : List RealBlock) :
    realLanglandsExponentList (ds.map realHermitianBlock).reverse =
      (realLanglandsExponentList ds).reverse.map (fun x => -x) := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    rw [List.map_cons, List.reverse_cons]
    rw [realLanglandsExponentList, List.flatMap_append]
    change realLanglandsExponentList (ds.map realHermitianBlock).reverse ++ _ = _
    rw [ih]
    simp [realLanglandsExponentList, rank_realHermitianBlock, realBlockExponent_realHermitianBlock]

/-- Negating and reversing lists of equal total exponent cannot produce a strict change in
dominance, because the two prefix comparisons at complementary cuts run in opposite directions. -/
private theorem not_strictlyBelow_hermitian_reverse (ds : List RealBlock) :
    ¬ RealLanglandsStrictlyBelow ds (ds.map realHermitianBlock).reverse := by
  let xs := realLanglandsExponentList ds
  unfold RealLanglandsStrictlyBelow
  rw [exponentList_hermitian_reverse]
  change (xs.sum = (xs.reverse.map (fun x => -x)).sum ∧ _ ∧ _) → False
  rintro ⟨htotal, hle, k, hk⟩
  rw [← List.sum_neg, List.sum_reverse] at htotal
  have hzero : xs.sum = 0 := by linarith
  have htake (j : ℕ) :
      ((xs.reverse.map (fun x => -x)).take j).sum = (xs.take (xs.length - j)).sum := by
    rw [← List.map_take, ← List.sum_neg, List.take_reverse, List.sum_reverse]
    have h := congrArg List.sum (List.take_append_drop (xs.length - j) xs)
    rw [List.sum_append, hzero] at h
    linarith
  change (xs.take k).sum < ((xs.reverse.map (fun x => -x)).take k).sum at hk
  have hkLen : k ≤ xs.length := by
    by_contra! h
    rw [List.take_of_length_le h.le, htake, Nat.sub_eq_zero_of_le h.le, List.take_zero,
      List.sum_nil, hzero] at hk
    exact (lt_irrefl _ hk)
  have hr := hle (xs.length - k)
  change (xs.take (xs.length - k)).sum ≤
    ((xs.reverse.map (fun x => -x)).take (xs.length - k)).sum at hr
  rw [htake, Nat.sub_sub_self hkLen] at hr
  rw [htake] at hk
  exact (not_lt_of_ge hr) hk

section Subquotient

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

private theorem stable_of_real
    (W : Submodule ℂ V) (hW : ∀ (X : Matrix (Fin n) (Fin n) ℝ) v,
      v ∈ W → π (1 ⊗ₜ X) v ∈ W) :
    ∀ Y v, v ∈ W → π Y v ∈ W := by
  intro Y
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
    intro v hv
    have hc : c ⊗ₜ[ℝ] X = c • (1 ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, LinearMap.smul_apply]
    exact W.smul_mem c (hW X v hv)
  | add X Y hX hY =>
    intro v hv
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hX v hv) (hY v hv)

private theorem isGKSubquotientMap_of_constituent {ds : List RealBlock}
    {W : Submodule ℂ (KF n ds)} {q : W →ₗ[ℂ] V}
    (hW : ∀ i f, f ∈ W → realStandardOperators n ds i f ∈ W)
    (hq : Function.Surjective q)
    (hact : ∀ i (f : W), q ⟨realStandardOperators n ds i f, hW i f f.2⟩ =
      Sum.elim (fun k => ρ k) (fun X => π (1 ⊗ₜ X)) i (q f)) :
    ∃ hW' : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W,
      IsGKSubquotientMap ρ π hW' q := by
  have hW' : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W :=
    ⟨fun k => hW (Sum.inl k), stable_of_real W (fun X => hW (Sum.inr X))⟩
  refine ⟨hW', hq, fun k w => hact (Sum.inl k) w, fun Y w => ?_⟩
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • (1 ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have he : (⟨realStandardLie n ds (c ⊗ₜ[ℝ] X) w, hW'.2 _ w w.2⟩ : W) =
        c • ⟨realStandardOperators n ds (Sum.inr X) w, hW (Sum.inr X) w w.2⟩ := by
      apply Subtype.ext
      simp [hc, realStandardOperators]
    rw [he, map_smul, hact (Sum.inr X) w, hc, map_smul, LinearMap.smul_apply]
    rfl
  | add X Y hX hY =>
    have he : (⟨realStandardLie n ds (X + Y) w, hW'.2 _ w w.2⟩ : W) =
        ⟨realStandardLie n ds X w, hW'.2 X w w.2⟩ +
          ⟨realStandardLie n ds Y w, hW'.2 Y w w.2⟩ := by
      apply Subtype.ext
      change realStandardLie n ds (X + Y) w.val =
        realStandardLie n ds X w.val + realStandardLie n ds Y w.val
      rw [map_add, LinearMap.add_apply]
    rw [he, map_add, hX, hY, map_add, LinearMap.add_apply]

private theorem exists_intertwiner_of_subquotient_top {ds : List RealBlock}
    {W : Submodule ℂ (KF n ds)} {hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W}
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q) (htop : W = ⊤)
    (hnt : Nontrivial V) :
    ∃ B : KF n ds →ₗ[ℂ] V, B ≠ 0 ∧ IsRealStandardIntertwiner n ρ π ds B := by
  let j : KF n ds →ₗ[ℂ] W :=
    LinearMap.id.codRestrict W (fun f => by rw [htop]; exact Submodule.mem_top)
  let B := q.comp j
  have hB0 : B ≠ 0 := by
    intro h
    let := hnt
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨w, hw⟩ := hq.1 v
    have he : B w.val = v := hw
    exact hv (by simpa only [h, LinearMap.zero_apply] using he.symm)
  refine ⟨B, hB0, ?_⟩
  constructor
  · intro k f
    let k' : Matrix.unitaryGroup (Fin n) ℝ := ⟨k.val.val, k.2⟩
    have hk : Unitary.toUnits k' = k.val := by ext; rfl
    refine ⟨rightTranslation_mem_kFiniteFunctions_realStandardModule n ds f.2 k.2, ?_⟩
    have he : realStandardRep n ds k' f = ⟨_, rightTranslation_mem_kFiniteFunctions_realStandardModule
        n ds f.2 k.2⟩ := Subtype.ext (by rw [realStandardRep_apply_coe, hk])
    rw [← he]
    exact hq.2.1 k' (j f)
  · intro X f
    refine ⟨rightDerivative_mem_kFiniteFunctions_realStandardModule n ds f.2 X, ?_⟩
    have he : realStandardLie n ds (1 ⊗ₜ X) f =
        ⟨_, rightDerivative_mem_kFiniteFunctions_realStandardModule n ds f.2 X⟩ :=
      Subtype.ext (realStandardLie_one_tmul_apply_coe n ds X f)
    rw [← he]
    exact hq.2.2 (1 ⊗ₜ X) (j f)

end Subquotient

end RealUnitaryHermitianParameter

open RealUnitaryHermitianParameter in
/-- Strict constituent dominance and Langlands quotient uniqueness imply Hermitian symmetry
for every irreducible unitarizable Langlands quotient. -/
theorem realUnitaryLanglandsParameterHermitian_of_unique
    (hU : RealLanglandsQuotientUniqueStatement.{uV}) :
    RealUnitaryLanglandsParameterHermitianStatement.{uV} := by
  intro n V _ _ ρ π ds A hgk hirr hadm hunit hr hord hpos hA0 hA
  let es := (ds.map realHermitianBlock).reverse
  have hperm : es.Perm (ds.map realHermitianBlock) := List.reverse_perm _
  have hr' : realRank (ds.map realHermitianBlock) = n :=
    (realRank_map_realHermitianBlock ds).trans hr
  have he : realRank es = n := (realRank_perm hperm).trans hr'
  have horde : IsRealLanglandsOrdered es := by
    change ((ds.map realHermitianBlock).reverse).Pairwise
      (fun x y => realBlockExponent y ≤ realBlockExponent x)
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hord.imp fun h => by
      simpa only [realBlockExponent_realHermitianBlock, neg_le_neg_iff] using h
  have hpose : ∀ d : ComplexCharacterData, RealBlock.induced d ∈ es → 0 < d.weight := by
    intro d hd
    obtain ⟨b, hb, hd'⟩ := List.mem_map.mp (hperm.mem_iff.mp hd)
    cases b with
    | character c => cases hd'
    | induced b =>
      have hd' : ComplexUnitary.hermitianData b = d := RealBlock.induced.inj hd'
      rw [← hd', ComplexUnitary.hermitianData_weight]
      exact hpos b hb
  have hC := hermitian_constituent hr hgk hunit (hA.surjective hirr hA0) hA
  have hirr' (W : Submodule ℂ V) (hK : ∀ k v, v ∈ W → ρ k v ∈ W)
      (hX : ∀ (X : Matrix (Fin n) (Fin n) ℝ) v, v ∈ W → π (1 ⊗ₜ X) v ∈ W) :
      W = ⊥ ∨ W = ⊤ :=
    hirr.2 W hK (stable_of_real W hX)
  let := hirr.1
  obtain ⟨W, hW, q, hq, hact⟩ :=
    realStandardConstituent_perm ρ (fun X => π (1 ⊗ₜ X)) hperm.symm hr' hirr' hC
  obtain ⟨hW', hq'⟩ := isGKSubquotientMap_of_constituent hW hq hact
  have htop : W = ⊤ := by
    by_contra hWtop
    exact not_strictlyBelow_hermitian_reverse ds
      (realLanglandsConstituentDominance n es ds he hr horde hord V ρ π hgk hirr hadm
        W hW' hWtop q hq' A hA0 hA)
  obtain ⟨B, hB0, hB⟩ := exists_intertwiner_of_subquotient_top hq' htop hirr.1
  exact (hU n V ρ π ds es A B hgk hirr hadm hr he hord horde hpos hpose hA0 hA hB0 hB).trans hperm

/-- The Langlands blocks of an irreducible unitarizable real module are invariant
under Hermitian duality up to permutation. -/
theorem realUnitaryLanglandsParameterHermitian :
    RealUnitaryLanglandsParameterHermitianStatement.{uV} :=
  realUnitaryLanglandsParameterHermitian_of_unique realLanglandsQuotientUnique.{uV}

end Langlands.Archimedean
