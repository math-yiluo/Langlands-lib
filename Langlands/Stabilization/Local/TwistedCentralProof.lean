import Langlands.Stabilization.Local.TwistedCentral
import Langlands.Stabilization.Local.TwistedRecursionProof
import Langlands.Stabilization.Local.CentralAverageProof
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.HarmonicAnalysis.Distribution.SmoothedPushforwardEvaluation

/-! # Averaging the measured compact row over the auxiliary center -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis StableSystem CompactSystem Langlands.AlgebraicGeometry.PointTopology
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
  {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
  {H : PointLaws D S}

namespace CentralTower

theorem covariance (A : Laws H) (p : rationalPoints Y.J) (z : B.Z) (g : N) :
    ∀ f, value D S g (B.translate g z f) p = value D S g f (B.center z⁻¹ * p) := by
  obtain ⟨he, hr, _⟩ := twistedRecursion D S H
  induction g using WellFoundedLT.induction with
  | _ g ih =>
    intro f
    unfold value
    erw [(hr p).1, (hr (B.center z⁻¹ * p)).1, he, he, A.point]
    congr 1
    refine Finset.sum_congr rfl fun l h => ?_
    have hl := (Finset.mem_filter.mp h).2
    obtain ⟨u, hu⟩ := classOf_surjective (B.W l).space.tests (S.cφ l g f)
    rw [A.compact l g hl z f u hu, ← hu]
    exact ih l hl u

private theorem finite_slices {X : Type} [Group X] [TopologicalSpace X]
    {Λ : Type} [AddCommGroup Λ] (C : HeightChart X Λ) (f : SchwartzBruhat X) :
    {a | C.compactCut (HeightChart.point a) f ≠ 0}.Finite := by
  let _ : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  have hc : IsLocallyConstant C.height := C.loc.comp (fun a => C.origin + a)
  refine ((f.hasCompactSupport.isCompact.image hc.continuous).finite_of_discrete).subset ?_
  intro a ha
  by_contra hn
  apply ha
  apply Hecke.TestFunction.ext
  intro x
  rw [HeightChart.compactCut_apply]
  by_cases hx : f x = 0
  · rw [hx, mul_zero]; rfl
  · have h : C.height x ≠ a := fun he => hn ⟨x, subset_tsupport _ hx, he⟩
    rw [HeightChart.point, ite_eq_right h, zero_mul]
    rfl

omit [CharZero F] in
private theorem fibre (A : Laws H) (g : N) (p : rationalPoints Y.J)
    (a : HeightImage (B.V g).φ) :
    IsCompact {z : B.Z | imageHeight B.levi (B.center z * p) g = a} := by
  let C := twistedHeight (B.W g).space.α
  let k (z : B.Z) := C.linear (Additive.ofMul ((B.levi g).L.chart.i (B.center z)))
  have hk (z t : B.Z) : k (z * t) = k z + k t := by
    unfold k
    erw [map_mul B.center, map_mul (B.levi g).L.chart.i]
    exact map_add C.linear _ _
  have he (z : B.Z) : imageHeight B.levi (B.center z * p) g =
      k z + imageHeight B.levi p g := by
    have hj : (B.levi g).L.chart.j (B.center z * p) =
        (B.levi g).L.chart.i (B.center z) * (B.levi g).L.chart.j p :=
      (B.levi g).L.chart.left (B.center z) p
    unfold imageHeight HeightChart.height
    rw [hj]
    have hmul (u v : rationalPoints (B.W g).space.G) :
        C.linear (Additive.ofMul (u * v)) =
          C.linear (Additive.ofMul u) + C.linear (Additive.ofMul v) :=
      map_add C.linear (Additive.ofMul u) (Additive.ofMul v)
    erw [hmul]
    exact add_left_comm _ _ _
  let U := {z : B.Z | imageHeight B.levi (B.center z * p) g = a}
  change IsCompact U
  rcases U.eq_empty_or_nonempty with h | ⟨t, ht⟩
  · rw [h]; exact isCompact_empty
  have ht' : k t + imageHeight B.levi p g = a := (he t).symm.trans ht
  have hu : U = (fun z => z * t) '' {z : B.Z | k z = 0} := by
    ext z
    change imageHeight B.levi (B.center z * p) g = a ↔ _
    rw [he, ← ht', add_left_inj]
    constructor
    · intro hz
      refine ⟨z * t⁻¹, ?_, inv_mul_cancel_right z t⟩
      change k (z * t⁻¹) = 0
      apply add_right_cancel (b := k t)
      rw [← hk, inv_mul_cancel_right, zero_add, hz]
    · rintro ⟨x, hx, rfl⟩
      exact (hk x t).trans ((congrArg (· + k t) hx).trans (zero_add _))
  rw [hu]
  exact (A.kernel g).image (continuous_id.mul continuous_const)

private theorem continuous_value (A : Laws H) (g : N) (f : (B.W g).space.tests.Test)
    (p : rationalPoints Y.J) : Continuous (fun z => value D S g f (B.center z * p)) := by
  let J : HarmonicAnalysis.Distribution (rationalPoints (B.V g).J) :=
    (D.row S p g).comp (B.W g).space.tests.classOf
  have hc : Continuous Y.E.includeCenter := continuous_rationalPointMap F Y.E.i.hom.hom
  have h : Continuous (fun z : B.Z => B.embed g z⁻¹) :=
    (B.levi g).L.chart.i.continuous.comp (hc.comp (B.e.continuous.comp continuous_inv))
  have ht := (HarmonicAnalysis.Distribution.isLocallyConstant_eval_leftTranslate J f).continuous.comp h
  refine ht.congr fun z => ?_
  change value D S g (B.translate g z⁻¹ f) p = _
  rw [covariance A, inv_inv]

private theorem projected (H : PointLaws D S) (g : N) (f : (B.W g).space.tests.Test) :
    ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
      ∀ p, Y.E.project p ∉ saturation (Conjugators (rationalTwist Y.θ)) Ω →
        ∀ z, value D S g f (B.center z * p) = 0 := by
  obtain ⟨K, hK, he⟩ := (twistedRecursion D S H).2.2.1 g ((B.W g).space.tests.classOf f)
  refine ⟨Y.E.project '' K, hK.image Y.E.continuous_project, ?_⟩
  intro p hp z
  apply he (B.center z * p)
  apply Set.disjoint_singleton_left.mpr
  rintro ⟨x, y, hy, eq⟩
  have hker : Y.E.project (B.center z) = 1 := by
    change B.center z ∈ Y.E.project.ker
    rw [Y.S.action.kernel]
    exact ⟨B.e z, rfl⟩
  apply hp
  refine ⟨MulOpposite.op (Y.E.project (MulOpposite.unop x)), _, ⟨y, hy, rfl⟩, ?_⟩
  change B.center z * p = (rationalTwist Y.φ).conj (MulOpposite.unop x) y at eq
  have hz := (congrArg Y.E.project eq).trans (Y.E.project_conj (MulOpposite.unop x) y)
  rw [map_mul, hker, one_mul] at hz
  exact hz

end CentralTower

open CentralTower

set_option maxHeartbeats 1200000 in
theorem twistedCentral : TwistedCentralStatement.{w} := by
  intro F _ _ _ _ _ Y N _ _ B D S H A g
  let : MulAction B.Z (rationalPoints Y.J) := MulAction.compHom _ B.center
  let T : (B.W g).space.tests.Test →ₗ[ℂ] (rationalPoints Y.J → ℂ) :=
    LinearMap.pi (fun p => (D.row S p g).comp (B.W g).space.tests.classOf)
  let height (p : rationalPoints Y.J) : HeightImage (B.V g).φ := imageHeight B.levi p g
  let cut (a : HeightImage (B.V g).φ) : Module.End ℂ (B.W g).space.tests.Test :=
    (twistedHeight (B.V g).φ).compactCut (HeightChart.point a)
  have control : CentralAverage.HeightControl height cut T B.Z := by
    refine ⟨finite_slices (twistedHeight (B.V g).φ), ?_, fibre A g, continuous_value A g⟩
    intro f p
    have eq := ((twistedRecursion D S H).2.1 p).2.2.2 g
      (HeightChart.point (imageHeight B.levi p g)) f
    simp only [HeightChart.point, ↓reduceIte, one_mul] at eq
    exact eq.symm
  have hc : Continuous (fun z => (B.χ z : ℂ)) := Y.S.continuous.comp B.e.continuous
  have av := CentralAverage.centralAverage.{0,0,0,0,0} height cut T control B.dz B.χ hc
  obtain ⟨I, ⟨hi, hχ, _⟩, _⟩ := av.2 (A.proj g) (B.translate g) (A.relations g)
    (fun z f p => covariance A p z g f)
  refine ⟨av.1, I, ⟨fun f p => congrFun (hi f) p, hχ, ?_⟩, ?_⟩
  · intro u
    obtain ⟨f, rfl⟩ := (A.relations g).1 u
    obtain ⟨Ω, hΩ, hz⟩ := projected H g f
    refine ⟨Ω, hΩ, ?_⟩
    intro p hp
    rw [hi]
    unfold CentralAverage.average
    apply integral_eq_zero_of_ae
    filter_upwards with z
    exact mul_eq_zero_of_left (hz p hp z) _
  · intro J hJ
    apply LinearMap.ext
    intro u
    obtain ⟨f, rfl⟩ := (A.relations g).1 u
    exact funext fun p => (hJ.1 f p).trans (congrFun (hi f) p).symm

end Langlands.Stabilization.Local.Twisted
