import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CoverCompletionField
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import Langlands.Correspondence.Laumon.PlaceCompletionDecomposition
import Langlands.Correspondence.Laumon.PlaceCompletionEmbedding
import Langlands.Correspondence.Laumon.PlaceLaurentEmbedding

/-! # The function field in a point completion -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing ValuativeRel
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped WithZero

namespace Langlands.Henniart.Laumon.PointCompletionChoice

universe u

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel Ideal.Quotient.field

variable {C : Scheme.{u}} [IsIntegral C] {z : C} (c : PointCompletionChoice C z)

/-- The embedding of the function field obtained by restricting the embedding of the
decomposition field. -/
def baseEmbedding : C.functionField →+* LaurentSeries c.datum.κ :=
  c.datum.ι₀.comp (algebraMap C.functionField (placeDecompositionField C c.W c.Q))

theorem sepValuation_algebraMap_le_one_iff (a : C.functionField) :
    c.datum.sepValuation (algebraMap C.functionField _ a) ≤ 1 ↔
      valuation (LaurentSeries c.datum.κ) (c.baseEmbedding a) ≤ 1 := by
  change closureValuation (LaurentSeries c.datum.κ) _
    (c.datum.ι (algebraMap C.functionField _ a)) ≤ 1 ↔ _
  rw [c.ι_algebraMap]
  exact Valuation.HasExtension.val_map_le_one_iff (valuation (LaurentSeries c.datum.κ))
    (closureValuation (LaurentSeries c.datum.κ) _) _

theorem sepValuation_algebraMap_lt_one_iff (a : C.functionField) :
    c.datum.sepValuation (algebraMap C.functionField _ a) < 1 ↔
      valuation (LaurentSeries c.datum.κ) (c.baseEmbedding a) < 1 := by
  change closureValuation (LaurentSeries c.datum.κ) _
    (c.datum.ι (algebraMap C.functionField _ a)) < 1 ↔ _
  rw [c.ι_algebraMap]
  exact Valuation.HasExtension.val_map_lt_one_iff (valuation (LaurentSeries c.datum.κ))
    (closureValuation (LaurentSeries c.datum.κ) _) _

set_option synthInstance.maxHeartbeats 400000 in
/-- The valuation of the point completion is centred on the maximal ideal of the stalk. -/
theorem baseEmbedding_center (a : C.presheaf.stalk z) :
    valuation (LaurentSeries c.datum.κ) (c.baseEmbedding (algebraMap _ C.functionField a)) ≤ 1 ∧
      (valuation (LaurentSeries c.datum.κ) (c.baseEmbedding (algebraMap _ C.functionField a)) < 1 ↔
        a ∈ maximalIdeal (C.presheaf.stalk z)) := by
  let R := Γ(C, c.W)
  let A := C.presheaf.stalk z
  let K := C.functionField
  let Ω := SeparableClosure K
  let p := (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal
  let : Algebra R A := TopCat.Presheaf.algebra_section_stalk C.presheaf (⟨z, c.mem⟩ : c.W)
  have : IsScalarTower R A K := functionField_isScalarTower C c.W ⟨z, c.mem⟩
  have : IsLocalization.AtPrime A p := c.isAffineOpen.isLocalization_stalk ⟨z, c.mem⟩
  have hpQ : c.Q.comap (algebraMap R (integralClosure R Ω)) = p := c.comap_eq
  let v := (valuation (LaurentSeries c.datum.κ)).comap c.baseEmbedding
  have hR (b : R) : v (algebraMap R K b) ≤ 1 ∧ (v (algebraMap R K b) < 1 ↔ b ∈ p) := by
    change (valuation (LaurentSeries c.datum.κ)) (c.baseEmbedding (algebraMap R K b)) ≤ 1 ∧
      ((valuation (LaurentSeries c.datum.κ)) (c.baseEmbedding (algebraMap R K b)) < 1 ↔ b ∈ p)
    rw [← c.sepValuation_algebraMap_le_one_iff, ← c.sepValuation_algebraMap_lt_one_iff,
      ← IsScalarTower.algebraMap_apply R K Ω, ← hpQ, Ideal.mem_comap]
    have hb := c.datum.integral (algebraMap R (integralClosure R Ω) b)
    rw [Subalgebra.coe_algebraMap] at hb
    exact ⟨hb.1, hb.2.symm⟩
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj p.primeCompl a
  change a * algebraMap R A (s : R) = algebraMap R A b at hbs
  have hs : v (algebraMap R K (s : R)) = 1 :=
    le_antisymm (hR s).1 (not_lt.mp fun h => s.property ((hR s).2.mp h))
  have hval : v (algebraMap A K a) = v (algebraMap R K b) := by
    have h := congrArg (fun t : A => v (algebraMap A K t)) hbs
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply R A K,
      ← IsScalarTower.algebraMap_apply R A K, hs, mul_one] at h
    exact h
  have hmem : a ∈ maximalIdeal A ↔ b ∈ p := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A p b, ← hbs,
      (IsLocalRing.maximalIdeal.isMaximal A).isPrime.mul_mem_iff_mem_or_mem]
    exact (or_iff_left (by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A p]
      exact s.property)).symm
  change v (algebraMap A K a) ≤ 1 ∧ (v (algebraMap A K a) < 1 ↔ a ∈ maximalIdeal A)
  rw [hval, hmem]
  exact hR b

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The function field is dense in the Laurent series field of the completion choice.
The chosen affine chart has a Dedekind ring of sections, the point prime is nonzero,
the point has finite residue field, and the function field has positive characteristic. -/
theorem denseRange_baseEmbedding [IsDedekindDomain Γ(C, c.W)]
    (hp : (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal ≠ ⊥)
    (hz : z ∈ C.finitePoints) (hchar : ringChar C.functionField ≠ 0) :
    DenseRange c.baseEmbedding := by
  let R := Γ(C, c.W)
  let K := C.functionField
  let Ω := SeparableClosure K
  let p := (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal
  have : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen C c.W c.isAffineOpen
  have : p.IsMaximal := c.isAffineOpen.isMaximal_primeIdealOf ⟨z, hz⟩ c.mem
  have : Finite (R ⧸ p) := c.isAffineOpen.finite_quotient_primeIdealOf ⟨z, hz⟩ c.mem
  have : c.Q.IsPrime := c.isMaximal.isPrime
  obtain ⟨κ, hκ, hκfin, j, hd, hj⟩ := exists_laurent_embedding_at_place R K p hp hchar
  let : Field κ := hκ
  let : Finite κ := hκfin
  let F := LaurentSeries κ
  let L := SeparableClosure F
  let : Algebra K F := j.toAlgebra
  let : Algebra K L := ((algebraMap F L).comp j).toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : NontriviallyNormedField F := localNormedField F
  have : IsUltrametricDist F := localNormedField_ultrametric F
  have : CompleteSpace F := localNormedField_complete F
  let v₀ : Valuation F ℤᵐ⁰ := Valued.v
  let v := closureValuation F L
  have : v₀.HasExtension v :=
    ⟨(ValuativeRel.isEquiv v₀ (valuation F)).trans (closureValuation_extends F L).val_isEquiv_comap⟩
  have hbase (r : R) : v (algebraMap K L (algebraMap R K r)) ≤ 1 ∧
      (v (algebraMap K L (algebraMap R K r)) < 1 ↔ r ∈ p) := by
    rw [IsScalarTower.algebraMap_apply K F L, Valuation.HasExtension.val_map_le_one_iff v₀ v,
      Valuation.HasExtension.val_map_lt_one_iff v₀ v]
    exact hj r
  obtain ⟨e, he⟩ :=
    exists_separableClosure_equiv_at_place (K := K) (Ω := Ω) v p c.Q c.comap_eq hbase
  let i := (separableClosure K L).val.comp e.toAlgHom
  obtain ⟨r, hrp, hr⟩ := p.ne_bot_iff.mp hp
  have hrQ : algebraMap R (integralClosure R Ω) r ∈ c.Q := by
    rw [← Ideal.mem_comap, c.comap_eq]
    exact hrp
  have hvr : v (i (algebraMap R Ω r)) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K Ω, i.commutes]
    exact (hbase r).2.mpr hrp
  obtain ⟨i₀, φ, hi₀, hi, hφ⟩ := exists_place_completion_galois (F := F) e hd c.Q he hr hvr
  let D : PlaceCompletionDatum C c.W c.Q :=
    ⟨κ, i₀, i.toRingHom, φ, hi₀, hi, hφ, he⟩
  obtain ⟨g, -, hg, hgι⟩ := exists_ringEquiv_of_denseRange c.datum.ι₀ D.ι₀
    c.datum.denseRange D.denseRange (c.datum.ι₀_vle_iff D hr hrQ)
  have hj' (a : K) : g (c.baseEmbedding a) = j a := by
    rw [baseEmbedding, RingHom.comp_apply, hgι]
    apply (algebraMap F L).injective
    change algebraMap F L (i₀ (algebraMap K (placeDecompositionField C c.W c.Q) a)) =
      algebraMap K L a
    exact (D.ι_eq (algebraMap K (placeDecompositionField C c.W c.Q) a)).symm.trans
      (i.commutes a)
  have hfun : (c.baseEmbedding : K → LaurentSeries c.datum.κ) = g.symm ∘ j := by
    funext a
    exact (RingEquiv.eq_symm_apply g).mpr (hj' a)
  rw [hfun]
  exact (g.symm.surjective.denseRange).comp hd hg

end Langlands.Henniart.Laumon.PointCompletionChoice
