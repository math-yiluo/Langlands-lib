import Langlands.Representation.RealReductive.UnitaryCollisionWeylFactors
import Langlands.Representation.RealReductive.UnitaryCompactTraceVolume
import Langlands.Representation.RealReductive.UnitaryLiePositiveChamberMass
import Langlands.Representation.RealReductive.UnitaryRootVandermondePairing

/-!
# The Weyl normalization of the unitary Lie algebra collision coefficient

The factorials in the compact Vandermonde pairing cancel the factorial
denominators of the compact trace volumes. The remaining ratio is the
quotient of the signature-preserving and full Weyl group orders.
-/

open Filter Matrix MeasureTheory MeasureTheory.Measure Set
open Langlands.LinearLieGroup Langlands.Shimura
open scoped Matrix.Norms.L2Operator Nat

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

local notation "Angles" => TorusAngles ι n
local notation "Pos" i:max => min n (p i)
local notation "Neg" i:max => n - min n (p i)
local notation "vol" k:max => (unitaryCompactTraceVolume k : ℂ)
local notation "τ" => (2 * (Real.pi : ℂ))

private local instance (k : ℕ) : MeasurableSpace (unitaryGroup (Fin k) ℂ) := borel _
private local instance (k : ℕ) : BorelSpace (unitaryGroup (Fin k) ℂ) := ⟨rfl⟩

private def compactFactorialProduct (k : ℕ) : ℂ :=
  ∏ j : Fin k, (j.val ! : ℂ)

local notation "facProd" k:max => compactFactorialProduct k

/-- The total trace-normalized mass of the definite group with one
factor \(U(n)\) for each index. -/
def unitaryLieDefiniteTraceMass (ι : Type*) [Fintype ι] (n : ℕ) : ℝ :=
  ∏ _i : ι, unitaryCompactTraceVolume n

private theorem unitaryCompactTraceVolume_mul_facProd (k : ℕ) :
    vol k * facProd k = τ ^ (∑ j ∈ Finset.range k, (j + 1)) := by
  rw [unitaryCompactTraceVolume, compactFactorialProduct, Complex.ofReal_prod,
    Fin.prod_univ_eq_prod_range (fun j => (j ! : ℂ)) k,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem sum_range_succ_add (a b : ℕ) :
    (∑ j ∈ Finset.range (a + b), (j + 1)) =
      (∑ j ∈ Finset.range a, (j + 1)) + (∑ j ∈ Finset.range b, (j + 1)) + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_succ, Finset.sum_range_succ (n := a + b), Finset.sum_range_succ (n := b),
        ih, Nat.mul_succ]
      omega

private theorem unitaryCompactTrace_pairing_split (a b : ℕ) :
    τ ^ (a * b) * (vol a * vol b) * (((a ! : ℂ) * facProd a) * ((b ! : ℂ) * facProd b)) =
      ((a ! : ℂ) * (b ! : ℂ) / ((a + b)! : ℂ)) *
        (((a + b)! : ℂ) * facProd (a + b)) * vol (a + b) := by
  calc
    _ = ((a ! : ℂ) * (b ! : ℂ)) * (vol a * facProd a * (vol b * facProd b) * τ ^ (a * b)) := by ring
    _ = ((a ! : ℂ) * (b ! : ℂ)) * (vol (a + b) * facProd (a + b)) := by
      rw [unitaryCompactTraceVolume_mul_facProd, unitaryCompactTraceVolume_mul_facProd,
        ← pow_add, ← pow_add, unitaryCompactTraceVolume_mul_facProd, sum_range_succ_add]
    _ = _ := by
      have h : ((a + b)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h]

omit [DecidableEq ι] in
private theorem prod_mul_mul (f g h : ι → ℂ) :
    (∏ i, f i * g i * h i) = (∏ i, f i) * (∏ i, g i) * (∏ i, h i) := by
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq ι] in
private theorem unitaryLieCompactTraceMass_eq_volumes :
    unitaryLieCompactTraceMass (n := n) p =
      ∏ i : ι, unitaryCompactTraceVolume (Pos i) * unitaryCompactTraceVolume (Neg i) := by
  unfold unitaryLieCompactTraceMass
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unitaryLieCompactTraceHaar, ← Set.univ_prod_univ, measureReal_prod_prod,
    measureReal_unitaryCompactTraceHaar_univ, measureReal_unitaryCompactTraceHaar_univ]

local notation "identityLabels" k:max => (fun _ : Fin k => circlePoint 0)

private def unitaryConstantClusterEquiv {n : ℕ} (c : UnitaryCluster (identityLabels n)) :
    UnitaryClusterFiber (identityLabels n) c ≃ Fin n :=
  Equiv.subtypeUnivEquiv fun _ => Subtype.ext (Finset.mem_image.mp c.prop).choose_spec.2

private theorem unitaryConstantClusterSize {n : ℕ}
    (c : UnitaryCluster (identityLabels n)) :
    unitaryClusterSize _ c = n :=
  (Fintype.card_congr (unitaryConstantClusterEquiv c)).trans (Fintype.card_fin n)

private theorem unitaryConstantClusterSignature {n : ℕ} (r : ℕ)
    (c : UnitaryCluster (identityLabels n)) :
    unitaryClusterSignature _ r c = min n r := by
  let e := (unitaryClusterOrderIso (identityLabels n) c).toEquiv.trans
    (unitaryConstantClusterEquiv c)
  let ef := Equiv.subtypeEquivOfSubtype e (p := fun j : Fin n => j.val < r)
  change (Finset.univ.filter (fun j => (e j).val < r)).card = _
  rw [← Fintype.card_subtype, Fintype.card_congr ef, Fintype.card_subtype, Fin.card_filter_val_lt]

private instance unitaryConstantClusterUnique (n : ℕ) :
    Unique (UnitaryCluster (identityLabels (n + 1))) where
  default := unitaryClusterLabel _ 0
  uniq c := Subtype.ext (Finset.mem_image.mp c.prop).choose_spec.2.symm

theorem weylRatio_unitary_zero :
    weylRatio ι n p (0 : Angles) =
      ∏ i : ι, ((Pos i)! : ℝ) * ((Neg i)! : ℝ) / (n ! : ℝ) := by
  rw [weylRatio_eq_prod_unitaryClusterWeylRatios]
  simp only [Pi.zero_apply]
  cases n with
  | zero =>
      let : IsEmpty (UnitaryCluster (identityLabels 0)) :=
        ⟨fun c => Fin.elim0 (Finset.mem_image.mp c.prop).choose⟩
      simp
  | succ n =>
      simp only [Fintype.prod_unique, unitaryConstantClusterSignature, unitaryConstantClusterSize]

omit [DecidableEq ι] in
theorem noncompactCollisionCount_unitary_zero :
    noncompactCollisionCount ι n p (0 : Angles) = unitaryLieBoostCrossCard n p := by
  rw [noncompactCollisionCount_eq_sum_unitaryClusterSignature, unitaryLieBoostCrossCard_eq_sum]
  simp only [Pi.zero_apply]
  cases n with
  | zero =>
      let : IsEmpty (UnitaryCluster (identityLabels 0)) :=
        ⟨fun c => Fin.elim0 (Finset.mem_image.mp c.prop).choose⟩
      simp
  | succ n =>
      simp only [Fintype.sum_unique, unitaryConstantClusterSignature, unitaryConstantClusterSize]

/-- The sign-aligned chamber coefficient equals the collision denominator
pairing times the Weyl order ratio and definite trace mass. -/
theorem unitaryLiePositiveChamberTraceMass_eq_weyl :
    unitaryLiePositiveChamberTraceMass n p =
      (-1 : ℂ) ^ noncompactCollisionCount ι n p (0 : Angles) *
        (weylRatio ι n p (0 : Angles) : ℂ) *
        collisionDerivative ι n (0 : Angles) unitaryLieVandermonde 0 *
        (unitaryLieDefiniteTraceMass ι n : ℂ) := by
  rw [unitaryLiePositiveChamberTraceMass, noncompactCollisionCount_unitary_zero,
    @unitaryLieCompactRootDerivative_factorials ι _ n (Classical.decEq ι) p,
    collisionDerivative_unitaryLieVandermonde_factorials,
    unitaryLieCompactTraceMass_eq_volumes, weylRatio_unitary_zero, unitaryLieDefiniteTraceMass]
  push_cast
  rw [show (-2 * (Real.pi : ℂ)) = (-1 : ℂ) * τ by ring, mul_pow]
  let d := unitaryLieCollisionDegree ι n
  let r := unitaryLieBoostCrossCard n p
  let W (i : ι) := ((Pos i)! : ℂ) * ((Neg i)! : ℂ) / (n ! : ℂ)
  let C (i : ι) := vol (Pos i) * vol (Neg i)
  let P (i : ι) := (((Pos i)! : ℂ) * facProd (Pos i)) * (((Neg i)! : ℂ) * facProd (Neg i))
  let D := (n ! : ℂ) * facProd n
  change (((-1 : ℂ) ^ r * τ ^ r) * (∏ i, C i)) * Complex.I ^ d * (∏ i, P i) =
    (-1 : ℂ) ^ r * (∏ i, W i) * (Complex.I ^ d * ∏ _i : ι, D) * (∏ _i : ι, vol n)
  have hr : τ ^ r = ∏ i : ι, τ ^ (Pos i * Neg i) := by
    change τ ^ unitaryLieBoostCrossCard n p = _
    rw [unitaryLieBoostCrossCard_eq_sum, Finset.prod_pow_eq_pow_sum]
  rw [hr]
  calc
    _ = (-1 : ℂ) ^ r * Complex.I ^ d * ∏ i, τ ^ (Pos i * Neg i) * C i * P i := by
      rw [prod_mul_mul (fun i => τ ^ (Pos i * Neg i)) C P]
      ring
    _ = (-1 : ℂ) ^ r * Complex.I ^ d * ∏ i, W i * D * vol n := by
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have h : Pos i + Neg i = n := Nat.add_sub_of_le (Nat.min_le_left _ _)
      simpa only [C, P, W, D, h] using unitaryCompactTrace_pairing_split (Pos i) (Neg i)
    _ = _ := by
      rw [prod_mul_mul W (fun _ => D) (fun _ => vol n)]
      ring

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

omit [DecidableEq ι] in
/-- On the definite product, the total Haar mass at trace scale \(c\) is
\(c\) times the product of the compact trace volumes. -/
theorem measureReal_unitaryLieDefinite_univ
    (μ : Measure (productUnitaryGroup ι n (fun _ => n))) [μ.IsHaarMeasure]
    {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι n μ (unitaryMatrices ι n (fun _ => n))
      (unitaryLie ι n (fun _ => n)) c) :
    μ.real univ = c * unitaryLieDefiniteTraceMass ι n := by
  classical
  let : MeasurableSpace (signatureUnitary n n) := borel _
  let : BorelSpace (signatureUnitary n n) := ⟨rfl⟩
  let : SecondCountableTopology (signatureUnitary n n) := secondCountableTopology_subgroup _
  let : LocallyCompactSpace (signatureUnitary n n) :=
    (isExpLieAlgebra_signatureUnitary n n).locallyCompactSpace
  let : SigmaFinite (definiteSignatureTraceHaar n) := inferInstance
  let σ : ι → ℕ := fun _ => n
  let ν := unitaryLieFactorProductMeasure σ (fun _ => definiteSignatureTraceHaar n)
  let : ν.IsHaarMeasure := isHaarMeasure_unitaryLieFactorProductMeasure σ _
  have hν : HasTraceDensity ι n ν (unitaryMatrices ι n σ) (unitaryLie ι n σ) 1 := by
    simpa only [Finset.prod_const_one] using
      hasTraceDensity_unitaryLieFactorProductMeasure σ
        (fun _ => definiteSignatureTraceHaar n) (fun _ => 1)
        (fun _ => hasExponentialDensity_definiteSignatureTraceHaar n)
  let a := c.toNNReal
  have ha : (a : ℝ) = c := Real.coe_toNNReal _ hc.le
  have ha0 : a ≠ 0 := by
    intro h
    exact hc.ne' (ha.symm.trans (by simp [h]))
  let : IsHaarMeasure (a • ν) := IsHaarMeasure.nnreal_smul (μ := ν) ha0
  have hνa := ((hasTraceDensity_unitaryLie_iff σ ν 1).mp hν).nnreal_smul a
  have heq : μ = a • ν :=
    (isExpLieAlgebra_unitaryLie ι n σ).eq_of_hasExponentialDensity
      (unitaryTraceForm_nondegenerate ι n σ) hc
      (by simpa only [ha, mul_one] using hνa)
      ((hasTraceDensity_unitaryLie_iff σ μ c).mp hμ)
  have hνmass : ν.real univ = unitaryLieDefiniteTraceMass ι n := by
    have hm : Measurable ((unitaryProductFactorEquiv σ).symm :
        (ι → signatureUnitary n n) → productUnitaryGroup ι n σ) :=
      (unitaryProductFactorEquiv σ).symm.continuous.measurable
    change (unitaryLieFactorProductMeasure σ _).real univ = _
    rw [unitaryLieFactorProductMeasure, map_measureReal_apply hm MeasurableSet.univ,
      Set.preimage_univ, measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
    simp only [← measureReal_def, measureReal_definiteSignatureTraceHaar_univ,
      unitaryLieDefiniteTraceMass]
  rw [heq, measureReal_nnreal_smul_apply, ha, hνmass]

end

end Langlands.RealReductive
