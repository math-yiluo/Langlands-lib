import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantSums
import Langlands.Endoscopy.EllipticSL2.MixedProductOrbits
import Langlands.Endoscopy.EllipticSL2.NonarchimedeanImage

/-! # The mixed regular transfer row as a product of orbital differences -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.Global Langlands.LocalField Langlands.Correspondence
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
open Cone

/-- The multiplier common to the two orbits, with the splitting parameter included. -/
def leading {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
    (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (hl : LocalClasses d) (hL : L ≠ 0)
    {z : Torus d} (hz : z.val.val.im ≠ 0) : ℂˣ :=
  Units.mk0 (normWeight d (t : F) * baseFactor v L z) (by
    refine mul_ne_zero ?_ ?_
    · intro h
      have h' := normWeight_sq (d := d) t.ne_zero
      rw [h] at h'
      norm_num at h'
    · rw [← factor_embed v L hz]
      exact (factor_ne_zero_iff v L hl hL z _).mpr ⟨hz, rfl⟩)

section Real
variable {d : ℝ} [Fact (¬ IsSquare d)] {z : Torus d}
  [MeasurableSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, ℝ))) (dt : Measure (Torus d)) (a t : ℝˣ)

def realLeading (hz : z.val.val.im ≠ 0) : ℂˣ :=
  leading AbsoluteValue.abs (realLambda a) t (localStatement.2.1 d).1 (by
    intro h
    have he := realLambda_sq a
    rw [h] at he
    norm_num at he) hz

def realOrbits (f : groupTests) (z : Torus d) (b : Bool) : ℂ :=
  groupOrbit μ f.val (orbitRep z (-1) b) / (dt.real Set.univ : ℂ)

theorem real_difference (f : groupTests) (hz : z.val.val.im ≠ 0) :
    regularTransfer μ dt f.val AbsoluteValue.abs (realLambda a) t (-1) z =
      (realLeading a t hz : ℂ) * pair true (realOrbits μ dt f z) := by
  have hm (b : Bool) : Matches z (orbitRep z (-1) b) := ⟨hz, orbitRep_trace z _ b⟩
  have hs := orbitRep_sign (localStatement.2.1 d).1 hz (neg_one_not_norm d)
  rw [regularTransfer, ite_eq_left hz, Fintype.sum_bool, factor, factor,
    ite_eq_left (hm true), ite_eq_left (hm false), hs, hs]
  simp only [pair, realOrbits, realLeading, leading, Units.val_mk0, ite_true, Bool.false_eq_true,
    ite_false]
  ring

end Real

section Finite
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField
private local instance : MeasurableSpace (SL(2, F.Carrier)) := borel _

variable {d : F.Carrier} [Fact (¬ IsSquare d)] {z : Torus d}
  {N : FiniteSheets.Normalization F d} (O : FiniteSheets.Orbits N)

def finiteLeading (N : FiniteSheets.Normalization F d) (hz : z.val.val.im ≠ 0) : ℂˣ :=
  leading (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d N.ψ) N.t
    (localStatement.1 F.Carrier d).1 (padicLambda_ne_zero d N.ψ) hz

def finiteOrbits (f : FiniteSheets.Source F) (hz : z.val.val.im ≠ 0) : Bool → ℂ :=
  orbitValue (O.m z hz) f

theorem finite_difference (f : FiniteSheets.Source F) (hz : z.val.val.im ≠ 0) :
    N.transfer f z = (finiteLeading N hz : ℂ) * pair true (finiteOrbits O f hz) := by
  have he := (FiniteSheets.Sheet.orbital_eq_read O f hz .ordinary).symm
  change N.transfer f z = normWeight d (N.t : F.Carrier) * orbitSum (O.m z hz) f
    (factor (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d N.ψ) z) at he
  rw [he, orbitSum_factor _ _ (localStatement.1 F.Carrier d).1 hz O.nonNorm, ← mul_assoc]
  rfl

end Finite

section Product
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] {N : Mixed.Choices d S} (O : Mixed.Quotients N)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- The selected determinant generators agree with the parameters of the orbit pairs. -/
def places [Fact (¬ IsSquare d)] : Selection d (I ⊕ S) :=
  mixed d r S (fun v => (O v).u) (fun v => (O v).nonNorm)

def orbits (y : Mixed.Source I S) (v : Row d W) : (I ⊕ S) → Bool → ℂ :=
  Sum.elim (fun i => realOrbits (μ i) (dt i) (y.1 i) (realPart r v i))
    (fun w => finiteOrbits (O w) (y.2 w) (Mixed.localize_regular v w))

variable [Fintype I]

def multiplier (N : Mixed.Choices d S) (v : Row d W) : ℂˣ :=
  (∏ i, realLeading (a i) (t i) (realPart_regular r v i)) *
    ∏ w, finiteLeading (N w) (Mixed.localize_regular v w)

theorem groupRows_eq (y : Mixed.Source I S) (v : Row d W) :
    Mixed.groupRows r N a t μ dt W y v = (multiplier r a t N v : ℂ) *
      ∏ i, pair true (orbits r O μ dt y v i) := by
  rw [Mixed.groupRows, mul_comm, Fintype.prod_sum_type, multiplier, Units.val_mul,
    Units.coe_prod, Units.coe_prod, mul_mul_mul_comm]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => real_difference (μ i) (dt i) (a i) (t i) (y.1 i)
      (realPart_regular r v i)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => finite_difference (O w) (y.2 w)
      (Mixed.localize_regular v w)

end Product
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
