import Langlands.Endoscopy.TransferFactor.ArchCentralFibre

/-! # Integration spaces for regular transfer rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open Langlands.QuotientIntegration Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

universe u v
namespace Fibre
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [LocallyCompactSpace A]
  {V : Type v} (B : TwistedSpace A V) (p : V) {dg : Measure A}
  (m : OrbitMeasure dg (B.centralizer p)) (χ : A →* ℂˣ) (c : ℂ)

/-- A full-centralizer orbit with its character and a scalar coefficient. -/
def orbit : Fibre.{v,u} V where
  X := LeftQuotient (B.centralizer p)
  volume := m.ν
  sf := by
    have := leftQuotient_locallyCompactSpace (B.centralizer p)
    have := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (B.centralizer p))
    have := m.compat.regular
    infer_instance
  weight q := c * weightedOrbit B p le_rfl χ (fun _ => 1) q
  point := cosetOrbit B p le_rfl

theorem orbit_integrand (f : V → ℂ) :
    (fun x => (orbit B p m χ c).weight x * f ((orbit B p m χ c).point x)) =
      fun x => c * weightedOrbit B p le_rfl χ f x := by
  funext x
  change c * weightedOrbit B p le_rfl χ (fun _ => 1) x * f (cosetOrbit B p le_rfl x) = _
  induction x using Quotient.inductionOn with
  | _ g =>
    unfold weightedOrbit
    split
    · change c * ((χ g : ℂ) * 1) * f (B.conj g p) = c * ((χ g : ℂ) * f (B.conj g p))
      rw [mul_one, mul_assoc]
    · simp

theorem orbit_good {f : V → ℂ} (h : Integrable (weightedOrbit B p le_rfl χ f) m.ν) :
    (orbit B p m χ c).Good f := by
  rw [Good, orbit_integrand]
  exact h.const_mul c

theorem orbit_eval (f : V → ℂ) :
    (orbit B p m χ c).eval f = c * orbital B p le_rfl m χ f := by
  rw [eval, orbit_integrand]
  exact integral_const_mul c (weightedOrbit B p le_rfl χ f) («μ» := m.ν)

end Fibre

namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K) (r : L.Row)

private theorem src_lc : LocallyCompactSpace (rationalPoints L.C.G) :=
  rationalPoint_locallyCompactSpace K L.C.G
private theorem tgt_lc : LocallyCompactSpace (rationalPoints L.C.J) :=
  rationalPoint_locallyCompactSpace K L.C.J

/-- The disjoint union on the matching locus, with raw coefficients. -/
def sourceFibre : Fibre.{v,v} (rationalPoints L.C.G) :=
  letI := L.src_lc
  Fibre.disjoint fun p : r.R.reps =>
    Fibre.orbit (rationalTwist L.C.α) p.val.val (L.C.D.orbit p.val) L.C.D.ω
      (rawFactor L.C.N L.C.b r.δ.val p.val)

/-- The stable class upstairs with coefficient one on each rational orbit. -/
def targetFibre : Fibre.{v,v} (rationalPoints L.C.J) :=
  letI := L.tgt_lc
  Fibre.disjoint fun q : r.T.reps =>
    Fibre.orbit (rationalTwist L.C.φ) q.val.val (L.C.S.orbit q.val) 1 1

variable [FiniteDimensional ℝ L.C.V]

theorem sourceFibre_good (f : L.Src) : (L.sourceFibre r).Good f.val := by
  let := L.src_lc
  apply (Fibre.good_disjoint _ _).mpr
  intro p
  exact Fibre.orbit_good _ _ _ _ _ (orbitalIntegrals.1 L.C.G L.C.V L.C.α L.C.D p.val f)

theorem sourceFibre_eval (f : L.Src) :
    (L.sourceFibre r).eval f.val = L.regular (.inl f) r := by
  let := L.src_lc
  unfold sourceFibre
  rw [Fibre.eval_disjoint _ _ ((Fibre.good_disjoint _ _).mp (L.sourceFibre_good r f))]
  change _ = transferSum L.C.N L.C.D L.C.b r.δ.val r.R f
  rw [transferSum, ← Finset.sum_coe_sort (s := r.R.reps)]
  exact Finset.sum_congr rfl fun p _ => Fibre.orbit_eval _ _ _ _ _ _

variable [FiniteDimensional ℝ L.C.W]

omit [FiniteDimensional ℝ L.C.V] in
theorem targetFibre_good (g : L.Tgt) : (L.targetFibre r).Good g.val := by
  let := L.tgt_lc
  apply (Fibre.good_disjoint _ _).mpr
  intro q
  exact Fibre.orbit_good _ _ _ _ _
    ((orbitalIntegrals.2 L.C.H L.C.J L.C.W L.C.β L.C.φ L.C.E L.C.S).1 q.val g)

omit [FiniteDimensional ℝ L.C.V] in
theorem targetFibre_eval (g : L.Tgt) :
    (L.targetFibre r).eval g.val = L.regular (.inr g) r := by
  let := L.tgt_lc
  unfold targetFibre
  rw [Fibre.eval_disjoint _ _ ((Fibre.good_disjoint _ _).mp (L.targetFibre_good r g))]
  change _ = stableOrbitalIntegral L.C.S r.δ.val r.T g
  rw [stableOrbitalIntegral, ← Finset.sum_coe_sort (s := r.T.reps)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fibre.orbit_eval, one_mul]
  rfl

theorem regular_samples (x : L.Sample) :
    L.samples (L.sourceFibre r) (L.targetFibre r) x = L.regular x r := by
  cases x with
  | inl f => exact L.sourceFibre_eval r f
  | inr g => exact L.targetFibre_eval r g

theorem regular_interpolates :
    Interpolates L.regular (L.samples (L.sourceFibre r) (L.targetFibre r)) := by
  intro s
  refine ⟨Finsupp.single r 1, fun x _ => ?_⟩
  rw [Finsupp.linearCombination_single, one_smul, regular_samples]

end Local
end Langlands.Endoscopy.TransferFactor.ArchCentral
