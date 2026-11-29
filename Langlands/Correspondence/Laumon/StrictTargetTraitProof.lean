import Langlands.Correspondence.Laumon.NearbyCyclesGaloisChart
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure

/-!
# Proof of the strict target trait statement

The strict end ring is a strictly henselian discrete valuation ring with maximal ideal `(t)`
(`StrictTargetTraitStructure`). Restriction of automorphisms of the separable generic closure is
multiplicative on the strict end ring and on its residue ring, and in both cases its kernel is
the group fixing the maximal unramified subextension. Every automorphism of the residue ring
over `k` lifts, and the residue action of the completed Galois group is the Library's
`absoluteResidueHom`, a Weil element of degree `n` acting as the `n`-th power of geometric
Frobenius.
-/

noncomputable section

universe u

open IsLocalRing Polynomial

namespace Langlands.Henniart.Laumon

section FiniteSubfield

/-- Two finite fields of the same cardinality embedded in a field have the same image: every
element of the image of the first lies in the image of the second. -/
theorem exists_eq_of_card_eq {K₁ K₂ L : Type*} [Field K₁] [Field K₂] [Field L] [Finite K₁]
    [Finite K₂] (h : Nat.card K₁ = Nat.card K₂) (f₁ : K₁ →+* L) (f₂ : K₂ →+* L) (x : K₁) :
    ∃ y : K₂, f₂ y = f₁ x := by
  classical
  let := Fintype.ofFinite K₁
  let := Fintype.ofFinite K₂
  have hcard : Fintype.card K₁ = Fintype.card K₂ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h]
  by_contra hx
  push Not at hx
  have hq : 1 < Fintype.card K₂ := Fintype.one_lt_card
  have hp := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hroot : ∀ z : L, z ^ Fintype.card K₂ = z →
      z ∈ (X ^ Fintype.card K₂ - X : L[X]).roots := fun z hz =>
    (mem_roots hp).mpr (by simp [hz])
  have hsub : (insert (f₁ x) (Finset.univ.image f₂)).val ⊆
      (X ^ Fintype.card K₂ - X : L[X]).roots := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hroot _ (by rw [← map_pow, ← hcard, FiniteField.pow_card])
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hle := card_le_degree_of_subset_roots hsub
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq L hq, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ f₂.injective, Finset.card_univ] at hle
  · omega
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hx

end FiniteSubfield

section Galois

variable {k : Type u} [Field k]

/-- An automorphism fixes the maximal unramified subextension exactly when its restriction to
the strict end ring is the identity. -/
theorem mem_fixingSubgroup_iff_strictRingGalois_eq_id (σ : Gal(endGenericClosure k/endField k)) :
    σ ∈ (endUnramifiedField k).fixingSubgroup ↔ strictRingGalois σ = RingHom.id _ := by
  constructor
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff] at h
    exact RingHom.ext fun x => Subtype.ext (Subtype.ext (h _ x.1.2))
  · intro h
    rw [mem_fixingSubgroup_endUnramifiedField_iff]
    intro a
    exact congrArg (fun y : endStrictRing k => ((y : endUnramifiedField k) : endGenericClosure k))
      (RingHom.congr_fun h (strictConstantsHom k a))

set_option maxHeartbeats 400000 in
/-- An automorphism fixes the maximal unramified subextension exactly when its residue
automorphism is the identity. -/
theorem mem_fixingSubgroup_iff_strictResidueGalois_eq_id
    (σ : Gal(endGenericClosure k/endField k)) :
    σ ∈ (endUnramifiedField k).fixingSubgroup ↔ strictResidueGalois σ = RingHom.id _ := by
  constructor
  · intro h
    have h' := (mem_fixingSubgroup_iff_strictRingGalois_eq_id σ).mp h
    refine Ideal.Quotient.ringHom_ext ?_
    change (strictResidueGalois σ).comp (strictResidue k) = (RingHom.id _).comp (strictResidue k)
    rw [strictResidueGalois_comp, h', RingHom.comp_id, RingHom.id_comp]
  · intro h
    rw [mem_fixingSubgroup_endUnramifiedField_iff]
    intro a
    have h1 := strictResidueGalois_strictConstantsResidue σ a
    rw [h, RingHom.id_apply] at h1
    exact congrArg Subtype.val (strictConstantsResidue_injective k h1).symm

variable (k) in
/-- Reduction of the constants of `k` is the map of `k` into the strict residue ring. -/
theorem strictConstantsResidue_endConstantsHom (a : k) :
    strictConstantsResidue k (endConstantsHom k a) = strictResidueBaseHom k a :=
  rfl

end Galois

section Completion

variable (k : Type u) [Field k] [Finite k]

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

local notation "X" => LaurentSeries k
local notation "Ωx" => SeparableClosure (LaurentSeries k)

open Langlands.LocalGalois.SepClosed Langlands.Weil.Local.SepClosed

set_option maxHeartbeats 800000 in
/-- **Lifting.** Every endomorphism of the strict residue ring over `k` is the residue
automorphism of an automorphism of the separable generic closure. -/
theorem exists_strictResidueGalois_eq (τ : strictResidueRing k →+* strictResidueRing k)
    (hτ : τ.comp (strictResidueBaseHom k) = strictResidueBaseHom k) :
    ∃ σ : Gal(endGenericClosure k/endField k), strictResidueGalois σ = τ := by
  let ψ := strictConstantsResidueEquiv k
  let φ := constantsClosureEquiv k
  let τC : endConstants k →+* endConstants k := ψ.symm.toRingHom.comp (τ.comp ψ.toRingHom)
  have hτC : ∀ a : k, τC (endConstantsHom k a) = endConstantsHom k a := by
    intro a
    apply ψ.injective
    change ψ (ψ.symm (τ (strictConstantsResidue k (endConstantsHom k a)))) =
      strictConstantsResidue k (endConstantsHom k a)
    rw [RingEquiv.apply_symm_apply, strictConstantsResidue_endConstantsHom]
    exact RingHom.congr_fun hτ a
  let ρ : AlgebraicClosure (localResidueField X) →+* AlgebraicClosure (localResidueField X) :=
    φ.toRingHom.comp (τC.comp φ.symm.toRingHom)
  have hcard : Nat.card (localResidueField X) = Nat.card k :=
    LocalField.Laurent.residueCardinality_eq k
  have hρ : ∀ f : localResidueField X,
      ρ (algebraMap _ (AlgebraicClosure (localResidueField X)) f) =
        algebraMap _ (AlgebraicClosure (localResidueField X)) f := by
    intro f
    obtain ⟨a, ha⟩ := exists_eq_of_card_eq hcard
      (algebraMap _ (AlgebraicClosure (localResidueField X))) (φ.toRingHom.comp (endConstantsHom k))
      f
    rw [← ha]
    change φ (τC (φ.symm (φ (endConstantsHom k a)))) = φ (endConstantsHom k a)
    rw [RingEquiv.symm_apply_apply, hτC]
  let ρA : AlgebraicClosure (localResidueField X) →ₐ[localResidueField X]
      AlgebraicClosure (localResidueField X) :=
    { ρ with commutes' := hρ }
  let ρE : Field.absoluteGaloisGroup (localResidueField X) :=
    AlgEquiv.ofBijective ρA (Algebra.IsAlgebraic.algHom_bijective ρA)
  obtain ⟨σx, hσx⟩ := absoluteResidueHom_surjective X Ωx ρE
  refine ⟨completionRestriction k σx, ?_⟩
  have key : ∀ c : endConstants k, restrictedConstant k σx c = τC c := by
    intro c
    have h := constantsClosureEquiv_map k σx c (restrictedConstant k σx c) rfl
    rw [hσx] at h
    apply φ.injective
    rw [← h]
    change φ (τC (φ.symm (φ c))) = φ (τC c)
    rw [RingEquiv.symm_apply_apply]
  refine RingHom.ext fun y => ?_
  obtain ⟨c, rfl⟩ := strictConstantsResidue_surjective k y
  rw [strictResidueGalois_strictConstantsResidue]
  change strictConstantsResidue k (restrictedConstant k σx c) = τ (strictConstantsResidue k c)
  rw [key]
  exact ψ.apply_symm_apply _

/-- **Weil degree.** A Weil element of degree `n` acts on the strict residue ring as the `n`-th
power of geometric Frobenius. -/
theorem strictResidueGalois_localProjection_pow (w : localWeilGroup X Ωx)
    (y : strictResidueRing k) :
    strictResidueGalois (completionRestriction k (localProjection X Ωx w)) y ^
        (Nat.card k ^ (localDegreeInt X Ωx w).toNat) =
      y ^ (Nat.card k ^ (-localDegreeInt X Ωx w).toNat) := by
  obtain ⟨c, rfl⟩ := strictConstantsResidue_surjective k y
  rw [strictResidueGalois_strictConstantsResidue, ← map_pow, ← map_pow]
  congr 1
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  exact completionRestriction_localProjection_pow k w c

set_option maxHeartbeats 800000 in
/-- **Completed residue action.** The strict residue ring is identified with the algebraic
closure of the residue field of `k((t))`, intertwining the residue automorphism of the
restriction of `σ` with `absoluteResidueHom σ`. -/
theorem exists_strictResidueRing_closureEquiv :
    ∃ φ : strictResidueRing k ≃+* AlgebraicClosure (localResidueField X),
      ∀ (σ : Gal(Ωx/X)) (y : strictResidueRing k),
        φ (strictResidueGalois (completionRestriction k σ) y) =
          AlgEquiv.toAlgHom (absoluteResidueHom X Ωx σ) (φ y) := by
  refine ⟨(strictConstantsResidueEquiv k).symm.trans (constantsClosureEquiv k), fun σ y => ?_⟩
  obtain ⟨c, rfl⟩ := strictConstantsResidue_surjective k y
  rw [strictResidueGalois_strictConstantsResidue]
  change constantsClosureEquiv k ((strictConstantsResidueEquiv k).symm
      (strictConstantsResidueEquiv k (restrictedConstant k σ c))) =
    AlgEquiv.toAlgHom (absoluteResidueHom X Ωx σ)
      (constantsClosureEquiv k ((strictConstantsResidueEquiv k).symm
        (strictConstantsResidueEquiv k c)))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  exact (constantsClosureEquiv_map k σ c _ rfl).symm

end Completion

/-- **The strict target trait and its Galois action.** -/
theorem strictTargetTraitGalois : StrictTargetTraitGaloisStatement.{u} := by
  intro k _ _
  exact ⟨⟨isStrictlyHenselianLocalRing_endStrictRing k, isDiscreteValuationRing_endStrictRing k,
      maximalIdeal_endStrictRing k⟩,
    endStrictRing_eq_closure k, exists_eq_div k, strictConstantsResidue_bijective k,
    fun σ τ => ⟨strictRingGalois_mul σ τ, strictResidueGalois_mul σ τ⟩,
    fun σ => ⟨mem_fixingSubgroup_iff_strictRingGalois_eq_id σ,
      mem_fixingSubgroup_iff_strictResidueGalois_eq_id σ⟩,
    exists_strictResidueGalois_eq k, strictResidueGalois_localProjection_pow k,
    exists_strictResidueRing_closureEquiv k⟩

end Langlands.Henniart.Laumon
