import Langlands.Correspondence.Laumon.PlaceCompletion
import Langlands.Correspondence.Laumon.PlaceLaurentEmbedding
import Langlands.Correspondence.Laumon.PlaceCompletionEmbedding
import Langlands.Correspondence.Laumon.PlaceCompletionDecomposition
import Langlands.Correspondence.Laumon.PlaceCompletionResidue
import Langlands.Galois.Local.ResidueProjectionInertia

/-! # Completion of the decomposition field at a place -/

open IntermediateField IsLocalRing Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped Pointwise WithZero

namespace Langlands.Henniart.Laumon

universe u

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel Ideal.Quotient.field

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Completion at a finite-residue place in positive characteristic, including the
comparison of decomposition groups, inertia and residue actions. -/
theorem placeCompletion : PlaceCompletionStatement.{u} := by
  intro R K Ω _ _ _ _ _ _ _ _ _ _ p _ hp hpfin hchar Q _ hQ
  let : Finite (R ⧸ p) := hpfin
  obtain ⟨κ, hκ, hκfin, j, hd, hj⟩ := exists_laurent_embedding_at_place R K p hp hchar
  let : Field κ := hκ
  let : Finite κ := hκfin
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
  let ρ (σ : Gal(L/F)) : Gal(Ω/K) := AlgEquiv.restrictScalarsHom K (φ σ)
  obtain ⟨hI, ψ, hψ, _⟩ :=
    exists_place_completion_residueEquiv (F := F) e hd Q he hr hvr ρ hφ
  refine ⟨κ, hκ, hκfin, i₀, i.toRingHom, φ, hi₀, hi, hφ, he, hI, ?_⟩
  let eκ := residueClosureEquiv F L
  refine ⟨ψ.trans eκ, ?_, ?_⟩
  · intro b c hc
    exact congrArg eκ (hψ b c hc)
  · intro σ b b' hb'
    let c : closureIntegers F L := ⟨i b, (he b).1⟩
    have hc' : (integerAut F L σ c : L) = i b' :=
      (hφ σ b).symm.trans (congrArg i hb'.symm)
    change eκ (ψ (Ideal.Quotient.mk Q b')) =
      AlgEquiv.toAlgHom (SepClosed.absoluteResidueHom F L σ) (eκ (ψ (Ideal.Quotient.mk Q b)))
    rw [hψ b c rfl, hψ b' (integerAut F L σ c) hc', SepClosed.absoluteResidueHom_residue]

end Langlands.Henniart.Laumon
