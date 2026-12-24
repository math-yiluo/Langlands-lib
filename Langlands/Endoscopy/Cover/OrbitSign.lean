import Langlands.Endoscopy.Cover.QuadraticSign
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof
import Langlands.Endoscopy.Weighted.RootNorm
import Mathlib.Analysis.Normed.Algebra.Basic

/-! # Quadratic signs on signed orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

open Weighted.RootCharacter

section Involution

variable {F L : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F] [CharZero F]
  [NormedField L] [NormedAlgebra F L] [FiniteDimensional F L]

private theorem sign_of_involution (σ : Gal(L/F)) (hs : Function.Involutive σ) (hn : σ ≠ 1)
    {A : Type u} [Group A] [TopologicalSpace A] (f : A →* Lˣ)
    (hc : Continuous fun x => (f x : L)) (hf : ∀ x, σ (f x : L) = f x) :
    ∃ ψ : A →* ℂˣ, Continuous ψ ∧ ∀ x, ψ x =
      if ∃ y : Lˣ, (f x : L) = y * σ y then 1 else -1 := by
  let H := signSubgroup σ hs
  let E := IntermediateField.fixedField H
  have hd : Module.finrank E L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_two_iff' 1]
    exact ⟨⟨σ, Or.inr rfl⟩, fun e => hn (congrArg Subtype.val e),
      fun g hg => Subtype.ext (g.property.resolve_left (fun e => hg (Subtype.ext e)))⟩
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace E := FiniteDimensional.proper F E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : Algebra.IsQuadraticExtension E L := ⟨hd⟩
  let g : A →* Eˣ := {
    toFun x := Units.mk0 ⟨f x, by
      apply (IntermediateField.mem_fixedField_iff H _).mpr
      rintro τ (rfl | rfl)
      · rfl
      · exact hf x⟩ (fun e => (f x).ne_zero (congrArg Subtype.val e))
    map_one' := Units.ext (Subtype.ext (congrArg Units.val (map_one f)))
    map_mul' x y := Units.ext (Subtype.ext (congrArg Units.val (map_mul f x y))) }
  have hg : Continuous g := Units.isEmbedding_val₀.continuous_iff.mpr
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr hc)
  obtain ⟨ψ, hψ, he⟩ := QuadraticSign.exists_sign hd
  refine ⟨ψ.comp g, hψ.comp hg, fun x => ?_⟩
  have hnorm (z : L) : algebraMap E L (Algebra.norm E z) = z * σ z := by
    let := Fintype.ofFinite H
    rw [Algebra.norm_eq_prod_automorphisms,
      ← (IntermediateField.subgroupEquivAlgEquiv H).toEquiv.prod_comp]
    let s : H := ⟨σ, Or.inr rfl⟩
    have hne : (1 : H) ≠ s := fun h => hn (congrArg Subtype.val h.symm)
    have hall : (Finset.univ : Finset H) = {1, s} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact a.property.imp Subtype.ext Subtype.ext
    rw [hall, Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
    rfl
  have hiff : g x ∈ (Units.map (Algebra.norm E : L →* E)).range ↔
      ∃ y : Lˣ, (f x : L) = y * σ y := by
    refine exists_congr fun y => ?_
    rw [Units.ext_iff, ← (algebraMap E L).injective.eq_iff]
    change algebraMap E L (Algebra.norm E (y : L)) = (f x : L) ↔ _
    rw [hnorm, eq_comm]
  rw [MonoidHom.comp_apply, he]
  simp only [hiff]

end Involution
namespace CoverDatum

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  [FiniteDimensional F K] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : Type v} [Finite R] (D : CoverDatum F K T R) (a : R)

omit [FiniteDimensional F K] in
private theorem swaps_agree {σ τ : K ≃ₐ[F] K} (hσ : D.act σ a = D.neg a)
    (hτ : D.act τ a = D.neg a) {y : Kˣ} (hy : y ∈ D.fieldUnits a) :
    σ (y : K) = τ (y : K) := by
  have hh : D.act (τ⁻¹ * σ) a = a := by
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, hσ, ← hτ]
    exact Equiv.symm_apply_apply _ _
  exact (τ.apply_symm_apply (σ (y : K))).symm.trans (congrArg τ (hy _ hh))

variable [CharZero F] [LocallyCompactSpace F]

/-- The norm sign on the units of the field of an unordered pair of indices. -/
theorem exists_pair_sign : ∃ ψ : D.pairUnits a →* ℂˣ, Continuous ψ ∧
    ∀ x : D.pairUnits a, ψ x = D.normSign a x.val := by
  by_cases ha : D.Symmetric a
  · obtain ⟨σ, hσ⟩ := ha
    let H := (MulAction.stabilizer (Equiv.Perm R) a).comap D.act
    let L := IntermediateField.fixedField H
    have hfix (z : K) : z ∈ L ↔ ∀ s : K ≃ₐ[F] K, D.act s a = a → s z = z :=
      IntermediateField.mem_fixedField_iff H z
    have hsq : D.act (σ * σ) a = a := by
      rw [map_mul, Equiv.Perm.mul_apply, hσ, D.commute, hσ, D.invol]
    let f : L → L := fun z => ⟨σ z, by
      apply (hfix _).mpr
      intro s hs
      have he : D.act s (D.act σ a) = D.act σ a := by rw [hσ, D.commute, hs]
      have hconj : D.act (σ⁻¹ * (s * σ)) a = a := by
        rw [map_mul, Equiv.Perm.mul_apply, map_inv, map_mul, Equiv.Perm.mul_apply, he]
        exact Equiv.symm_apply_apply _ _
      exact (σ.apply_symm_apply (s (σ z))).symm.trans
        (congrArg σ ((hfix _).mp z.property _ hconj))⟩
    have hf : Function.Involutive f := fun z => Subtype.ext ((hfix _).mp z.property _ hsq)
    let τ : Gal(L/F) := {
      toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_mul' x y := Subtype.ext (map_mul σ _ _)
      map_add' x y := Subtype.ext (map_add σ _ _)
      commutes' x := Subtype.ext (σ.commutes x) }
    have hn : τ ≠ 1 := by
      intro he
      apply D.free a
      refine hσ.symm.trans (show σ ∈ H from ?_)
      rw [← IntermediateField.fixingSubgroup_fixedField H,
        IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      exact congrArg Subtype.val (DFunLike.congr_fun he (⟨z, hz⟩ : L))
    let g : D.pairUnits a →* Lˣ := {
      toFun x := Units.mk0 ⟨x.val, (hfix _).mpr fun s hs => x.property s (Or.inl hs)⟩
        (fun e => x.val.ne_zero (congrArg Subtype.val e))
      map_one' := Units.ext (Subtype.ext rfl)
      map_mul' _ _ := Units.ext (Subtype.ext rfl) }
    have hc : Continuous (fun x => (g x : L)) := Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (Units.continuous_val.comp continuous_subtype_val)
    obtain ⟨ψ, hψ, hψe⟩ := sign_of_involution τ hf hn g hc
      (fun x => Subtype.ext (x.property σ (Or.inr hσ)))
    refine ⟨ψ, hψ, fun x => ?_⟩
    have hi : (∃ y : Lˣ, (g x : L) = y * τ y) ↔ D.IsNorm a x.val := by
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨Units.map (algebraMap L K : L →* K) y, (hfix _).mp (y : L).property,
          σ, hσ, congrArg Subtype.val hy⟩
      · rintro ⟨y, hy, s, hs, he⟩
        rw [D.swaps_agree a hs hσ hy] at he
        exact ⟨Units.mk0 (⟨y, (hfix _).mpr hy⟩ : L) (fun e => y.ne_zero (congrArg Subtype.val e)),
          Subtype.ext he⟩
    simp only [hψe, hi, normSign, ite_eq_left (show D.Symmetric a from ⟨σ, hσ⟩)]
  · exact ⟨1, continuous_const, fun x => by simp [normSign, ha]⟩

end CoverDatum
end Langlands.Endoscopy.Cover
