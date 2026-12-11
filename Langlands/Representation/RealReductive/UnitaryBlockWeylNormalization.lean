import Langlands.Representation.RealReductive.UnitaryBlockOrbitalLimitReduction
import Langlands.Representation.RealReductive.UnitaryBlockPlaneWaveLimit
import Langlands.Representation.RealReductive.UnitaryBlockTraceDensity
import Langlands.Representation.RealReductive.UnitaryLieWeylNormalization

/-! # The Weyl coefficient in the unitary block identity limit -/

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ContDiff Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "sig" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "One" => (PUnit : Type)
local notation "p₀" => definiteSignature ι n
local notation "U" => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p₀)

private local instance (m q : ℕ) : MeasurableSpace (signatureUnitary m q) := borel _
private local instance (m q : ℕ) : BorelSpace (signatureUnitary m q) := ⟨rfl⟩
private local instance (b : B) : SecondCountableTopology (UnitaryBlockFactor a p₀ b) :=
  secondCountableTopology_subgroup _

/-- The product of the trace volumes of the compact unitary eigenvalue blocks. -/
def unitaryBlockDefiniteTraceMass : ℝ :=
  ∏ b : B, unitaryCompactTraceVolume (k b)

/-- The total mass of the definite block group at trace scale `c`. -/
theorem measureReal_unitaryBlockDefinite_univ (ν : Measure U) [ν.IsHaarMeasure]
    {c : ℝ} (hc : 0 < c) (hν : HasUnitaryProductBlockTraceDensity a p₀ ν c) :
    ν.real univ = c * unitaryBlockDefiniteTraceMass a := by
  have hsig (b : B) : unitaryClusterSignature (a b.1) n b.2 = k b := by
    rw [unitaryClusterSignature, Finset.filter_true_of_mem]
    · exact Fintype.card_fin _
    · exact fun j _ ↦ (unitaryClusterCoordinates (a b.1) ⟨b.2, j⟩).isLt
  have hmass : (unitaryBlockTraceHaar a p₀).real univ = unitaryBlockDefiniteTraceMass a := by
    have hm : Measurable (⇑(unitaryProductBlockFactorEquiv a p₀).symm) :=
      (unitaryProductBlockFactorEquiv a p₀).symm.continuous.measurable
    rw [unitaryBlockTraceHaar, unitaryBlockFactorProductMeasure, map_measureReal_apply hm
      MeasurableSet.univ,
      Set.preimage_univ, measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    change (signatureTraceHaar (k b) (unitaryClusterSignature (a b.1) n b.2)).real univ =
      unitaryCompactTraceVolume (k b)
    rw [hsig, signatureTraceHaar_definite, measureReal_definiteSignatureTraceHaar_univ]
  rw [eq_smul_unitaryBlockTraceHaar_of_density a p₀ ν hc hν,
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hc.le, hmass]

open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial

variable [DecidableEq ι]

private theorem unitaryBlockCollisionDerivative_linear_zero :
    unitaryBlockCollisionDerivative a (unitaryBlockLinearVandermonde a) 0 =
      ∏ b : B, collisionDerivative One (k b) 0 unitaryLieVandermonde 0 := by
  rw [funext (unitaryBlockLinearVandermonde_eq_prod_singleton a)]
  simpa only [map_zero, Pi.zero_apply] using
    unitaryBlockCollisionDerivative_eq_prod_singleton a
      (s := fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ unitaryLieVandermonde)
      (fun _ ↦ contDiff_lieVandermonde.contDiffOn) (x := 0) (fun _ ↦ mem_univ _)

/-- Multiply the sign, Weyl ratio, denominator pairing and compact volume across the blocks. -/
theorem unitaryBlockTraceCollisionMass_eq_weyl :
    unitaryBlockTraceCollisionMass a p =
      (-1 : ℂ) ^ unitaryBlockNoncompactRootCount a p * (unitaryBlockWeylRatio a p : ℂ) *
        unitaryBlockCollisionDerivative a (unitaryBlockLinearVandermonde a) 0 *
        (unitaryBlockDefiniteTraceMass a : ℂ) := by
  let ratio (b : B) : ℝ :=
    ((sig b).factorial : ℝ) * (k b - sig b).factorial / (k b).factorial
  let pairing (b : B) : ℂ := collisionDerivative One (k b) 0 unitaryLieVandermonde 0
  let count (b : B) : ℕ := sig b * (k b - sig b)
  have hcount : unitaryBlockNoncompactRootCount a p = ∑ b : B, count b :=
    (Fintype.sum_sigma count).symm
  have hratio : unitaryBlockWeylRatio a p = ∏ b : B, ratio b :=
    (Fintype.prod_sigma ratio).symm
  have hcoeff (b : B) :
      unitaryLiePositiveChamberTraceMass (k b) (fun _ : One ↦ sig b) =
        (-1 : ℂ) ^ count b * (ratio b : ℂ) * pairing b *
          (unitaryCompactTraceVolume (k b) : ℂ) := by
    have hs : sig b ≤ k b := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    rw [unitaryLiePositiveChamberTraceMass_eq_weyl, noncompactCollisionCount_unitary_zero,
      unitaryLieBoostCrossCard_eq_sum, weylRatio_unitary_zero, unitaryLieDefiniteTraceMass]
    simp only [Fintype.sum_unique, Fintype.prod_unique, min_eq_right hs, count, ratio, pairing]
  rw [unitaryBlockTraceCollisionMass, hcount, hratio, unitaryBlockCollisionDerivative_linear_zero,
    unitaryBlockDefiniteTraceMass, ← Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod,
    Complex.ofReal_prod]
  simp_rw [hcoeff, Finset.prod_mul_distrib, pairing]

end Langlands.RealReductive
