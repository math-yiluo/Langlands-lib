import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.PlaceCompletionProof

/-!
# Completion data extending a prescribed embedding into Laurent series

The proof of `Langlands.Henniart.Laumon.placeCompletion` (`PlaceCompletionStatement`, module
`PlaceCompletionProof`) builds a dense embedding of the decomposition field of a place into a
Laurent series field from a dense embedding `j : K → κ((t))` of the fraction field centered at
the place, which it obtains from `exists_laurent_embedding_at_place`. This module runs the same
construction from a prescribed `j` and records that the resulting embedding of the
decomposition field restricts to `j` on `K`.
-/

noncomputable section

open IntermediateField IsLocalRing Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped Pointwise WithZero

namespace Langlands.Henniart.Laumon

universe u

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Completion data from a prescribed embedding.** Let `R` be a Dedekind domain with fraction
field `K`, `Ω` a separable closure of `K`, `p` a nonzero ideal of `R`, `Q` a prime of the integral
closure of `R` in `Ω` above `p`, and `j : K → κ((t))` a dense embedding into Laurent series over
a finite field `κ` such that an element `r` of `R` has `v(j r) ≤ 1`, with `v(j r) < 1` exactly
when `r ∈ p`. Then there are a dense embedding `ι₀` of the decomposition field `K_Q` into
`κ((t))` restricting to `j` on `K`, an extension `ι` of it to the separable closures centered at
`Q`, and an isomorphism `φ` of the absolute Galois group of `κ((t))` with `Gal(Ω/K_Q)`
compatible with `ι`. -/
theorem exists_placeCompletion_of_embedding {R K Ω : Type u} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω]
    [IsScalarTower R K Ω] [IsSepClosure K Ω] (p : Ideal R) (hp : p ≠ ⊥)
    {κ : Type u} [Field κ] [Finite κ] (j : K →+* LaurentSeries κ) (hd : DenseRange j)
    (hj : ∀ r : R, Valued.v (j (algebraMap R K r)) ≤ (1 : ℤᵐ⁰) ∧
      (Valued.v (j (algebraMap R K r)) < (1 : ℤᵐ⁰) ↔ r ∈ p))
    (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R (integralClosure R Ω)) = p) :
    ∃ (ι₀ : fixedField (MulAction.stabilizer Gal(Ω/K) Q) →+* LaurentSeries κ)
      (ι : Ω →+* SeparableClosure (LaurentSeries κ))
      (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) ≃ₜ*
        Gal(Ω/fixedField (MulAction.stabilizer Gal(Ω/K) Q))),
      DenseRange ι₀ ∧
      (∀ a : fixedField (MulAction.stabilizer Gal(Ω/K) Q),
        ι a = algebraMap (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) (ι₀ a)) ∧
      (∀ σ a, ι (φ σ a) = σ (ι a)) ∧
      (∀ b : integralClosure R Ω,
        closureValuation (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) (ι b) ≤ 1 ∧
          (b ∈ Q ↔
            closureValuation (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) (ι b) < 1)) ∧
      ∀ a : K, ι₀ (algebraMap K (fixedField (MulAction.stabilizer Gal(Ω/K) Q)) a) = j a := by
  let F := LaurentSeries κ
  let L := SeparableClosure F
  let : Algebra K F := j.toAlgebra
  let : Algebra K L := ((algebraMap F L).comp j).toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : NontriviallyNormedField F := localNormedField F
  have : IsUltrametricDist F := localNormedField_ultrametric F
  have : CompleteSpace F := localNormedField_complete F
  let v₀ : Valuation F ℤᵐ⁰ := Valued.v
  let v := closureValuation F L
  have : v₀.HasExtension v :=
    ⟨(ValuativeRel.isEquiv v₀ (ValuativeRel.valuation F)).trans
      (closureValuation_extends F L).val_isEquiv_comap⟩
  have hbase (r : R) : v (algebraMap K L (algebraMap R K r)) ≤ 1 ∧
      (v (algebraMap K L (algebraMap R K r)) < 1 ↔ r ∈ p) := by
    rw [IsScalarTower.algebraMap_apply K F L,
      Valuation.HasExtension.val_map_le_one_iff v₀ v,
      Valuation.HasExtension.val_map_lt_one_iff v₀ v]
    exact hj r
  obtain ⟨e, he⟩ :=
    exists_separableClosure_equiv_at_place (K := K) (Ω := Ω) v p Q hQ hbase
  let i := (separableClosure K L).val.comp e.toAlgHom
  obtain ⟨r, hrp, hr⟩ := p.ne_bot_iff.mp hp
  have hvr : v (i (algebraMap R Ω r)) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K Ω, i.commutes]
    exact (hbase r).2.mpr hrp
  obtain ⟨i₀, φ, hi₀, hi, hφ⟩ := exists_place_completion_galois (F := F) e hd Q he hr hvr
  refine ⟨i₀, i.toRingHom, φ, hi₀, hi, hφ, he, fun a ↦ ?_⟩
  apply (algebraMap F L).injective
  rw [← hi]
  exact i.commutes a

end Langlands.Henniart.Laumon
