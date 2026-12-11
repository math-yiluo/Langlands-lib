import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricRegrouping
import Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre

/-! # The regular geometric side in covolume form -/

open NumberField
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- On regular finite support, the rational geometric sum equals the sum over
stable and ordinary adelic classes with the reference covolume and the
relative Hasse multiplicity. -/
theorem harrisKottwitzRegularGeometricSide : HarrisKottwitzRegularGeometricSideStatement D := by
  apply harrisKottwitzRegularGeometricSide_of_card D
  intro hD γ η hreg hgeo
  rw [card_regularRationalClassesAtRealAndFinite D hD γ hreg]
  let : Algebra.IsCentral K A := D.central
  let : IsSimpleRing A := D.simple
  let : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq (fun r => ((algebraMap E K).map_rat_algebraMap r).symm)
  have hdegree : Module.finrank ℚ K = Module.finrank ℚ E * 2 := by
    rw [← Module.finrank_mul_finrank ℚ E K, Algebra.IsQuadraticExtension.finrank_eq_two E K]
  have hlift (x : E) : ∃ y : K, algebraMap K A y = algebraMap E A x := by
    apply (Algebra.mem_bot (R := K)).mp
    apply Algebra.IsCentral.out
    exact Subalgebra.mem_center_iff.mpr (fun a => (Algebra.commutes x a).symm)
  choose f hf using hlift
  let e : E →+* K :=
    { toFun := f
      map_one' := (algebraMap K A).injective (by simp only [hf, _root_.map_one])
      map_mul' := fun a b => (algebraMap K A).injective (by simp only [_root_.map_mul, hf])
      map_zero' := (algebraMap K A).injective (by simp only [hf, map_zero])
      map_add' := fun a b => (algebraMap K A).injective (by simp only [map_add, hf]) }
  let involution := D.involution
  have onCenter := D.onCenter
  have rank_gt_one := D.rank_gt_one
  have central := D.central
  have simple := D.simple
  have finite := D.finite
  have dimension := D.dimension
  let : Algebra E K := e.toAlgebra
  let : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq (fun r => ((algebraMap E K).map_rat_algebraMap r).symm)
  let : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq (fun a => (hf a).symm)
  let : Algebra.IsQuadraticExtension E K :=
    { finrank_eq_two' := Nat.eq_of_mul_eq_mul_left
        (show 0 < Module.finrank ℚ E from Module.finrank_pos)
        ((Module.finrank_mul_finrank ℚ E K).trans hdegree) }
  let D' : CentralSimpleUnitaryData E K A n :=
    { involution := involution
      onCenter := onCenter
      rank_gt_one := rank_gt_one
      central := central
      simple := simple
      finite := finite
      dimension := dimension }
  exact relativeHasseMultiplicity_eq_of_geometricConjugacy D' hD hreg hgeo

end Langlands.Shimura.KottwitzGlobal
