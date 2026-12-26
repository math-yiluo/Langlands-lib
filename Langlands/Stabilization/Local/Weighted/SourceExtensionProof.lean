import Langlands.Stabilization.Local.Weighted.SourceExtensionStatement
import Langlands.Stabilization.Local.Weighted.EquivariantProof

/-! # Finite orbit support on almost compact tests -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : SourceSpace F)

private theorem cover {S : Set (rationalPoints A.G)} (h : FiniteOrbits (rationalTwist A.α) S) :
    ∃ Y : Finset (HeightImage A.α), ∀ x ∈ S, (twistedHeight A.α).height x ∈ Y := by
  obtain ⟨R, hr, hc⟩ := h
  let Y := (hr.image (twistedHeight A.α).height).toFinset
  refine ⟨Y, fun x hx => ?_⟩
  obtain ⟨r, hR, g, _, rfl⟩ := hc x hx
  apply ((heightOrbitCut A Y).saturated g r).mpr
  exact (hr.image _).mem_toFinset.mpr ⟨r, hR, rfl⟩

private def sliceSum (Y : Finset (HeightImage A.α)) (f : (twistedHeight A.α).ac) :
    SchwartzBruhat (rationalPoints A.G) := ∑ y ∈ Y, (twistedHeight A.α).slice y f

private theorem sliceSum_val (Y : Finset (HeightImage A.α)) (f : (twistedHeight A.α).ac)
    (x : rationalPoints A.G) : sliceSum A Y f x =
      if (twistedHeight A.α).height x ∈ Y then f.val x else 0 := by
  let C := twistedHeight A.α
  change (schwartzBruhatSubmodule _).subtype (∑ y ∈ Y, C.slice y f) x = _
  rw [map_sum, Finset.sum_apply]
  change (∑ y ∈ Y, HeightChart.point y (C.height x) * f.val x) = _
  simp [HeightChart.point, ite_mul, C]

private def cutSum (Y : Finset (HeightImage A.α)) := ∑ y ∈ Y, (sourceChart A).component y

private theorem cutSum_class (Y : Finset (HeightImage A.α)) (f : (twistedHeight A.α).ac) :
    cutSum A Y ((sourceChart A).almost.classOf f) = A.tests.classOf (sliceSum A Y f) := by
  unfold cutSum sliceSum
  rw [LinearMap.sum_apply]
  exact (map_sum A.tests.classOf (fun y => (twistedHeight A.α).slice y f) Y).symm

private theorem restrict_cutSum (δ : almostGeom A) :
    ∃ Y, δ.val = (restrictGeom A δ).val.comp (cutSum A Y) := by
  obtain ⟨S, hs, hδ⟩ := δ.property
  obtain ⟨Y, hy⟩ := cover A hs
  refine ⟨Y, LinearMap.ext fun x => ?_⟩
  obtain ⟨f, rfl⟩ := (sourceChart A).almost.kernel.mkQ_surjective x
  change δ.val _ = (restrictGeom A δ).val (cutSum A Y ((sourceChart A).almost.classOf f))
  rw [cutSum_class]
  change δ.val ((sourceChart A).almost.classOf f) =
    δ.val ((sourceChart A).almost.classOf ((twistedHeight A.α).includeTest (sliceSum A Y f)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply hδ
  intro t ht
  change f.val t - sliceSum A Y f t = 0
  rw [sliceSum_val, ite_eq_left (hy t ht), sub_self]

private theorem geom_finite (δ : almostGeom A) : FiniteComponents (sourceChart A) δ.val := by
  obtain ⟨Y, he⟩ := restrict_cutSum A δ
  refine ⟨Y, fun x hx => ?_⟩
  rw [he]
  change (restrictGeom A δ).val (cutSum A Y x) = 0
  erw [cutSum, LinearMap.sum_apply, Finset.sum_eq_zero hx, map_zero]

private theorem geom_surjective : Function.Surjective (restrictGeom A) := by
  intro T
  obtain ⟨S, hs, hT⟩ := T.property
  obtain ⟨Y, hy⟩ := cover A hs
  let U : Dist (sourceChart A).almost := T.val.comp (cutSum A Y)
  have hu : U ∈ almostGeom A := by
    refine ⟨S, hs, fun f hf => ?_⟩
    change T.val (cutSum A Y ((sourceChart A).almost.classOf f)) = 0
    rw [cutSum_class]
    apply hT
    intro x hx
    change sliceSum A Y f x = 0
    rw [sliceSum_val, ite_eq_left (hy x hx)]
    exact hf x hx
  refine ⟨⟨U, hu⟩, Subtype.ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨f, rfl⟩ := A.tests.kernel.mkQ_surjective x
  change T.val (cutSum A Y ((sourceChart A).almost.classOf ((twistedHeight A.α).includeTest f))) =
    T.val (A.tests.classOf f)
  erw [cutSum_class, ← sub_eq_zero, ← map_sub, ← map_sub A.tests.classOf]
  apply hT
  intro t ht
  change sliceSum A Y ((twistedHeight A.α).includeTest f) t -
    (show SchwartzBruhat (rationalPoints A.G) from f) t = 0
  erw [sliceSum_val, ite_eq_left (hy t ht)]
  exact sub_self _

private theorem regular_geom (p : Regular A.α) :
    (sourceChart A).almost.eval p ∈ almostGeom A := by
  let B := rationalTwist A.α
  let C := twistedHeight A.α
  let S := {x | B.IsConjugate ⊤ p.val x}
  refine ⟨S, ⟨{p.val}, Set.finite_singleton _, fun x hx => ⟨p.val, rfl, hx⟩⟩, fun f hf => ?_⟩
  let g := C.slice (C.height p.val) f
  have hz : weightedOrbit B p.val (A.D.le p) A.D.ω g = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        have ha : (show C.ac from f).val (B.conj a p.val) = 0 :=
          hf _ ⟨a, Subgroup.mem_top a, rfl⟩
        rw [descend_mk]
        change _ * (HeightChart.point _ _ * (show C.ac from f).val (B.conj a p.val)) = 0
        rw [ha, mul_zero, mul_zero]
    · rfl
  change sqrtDiscriminant A.α p.val * ∫ q, weightedOrbit B p.val (A.D.le p) A.D.ω g q
    ∂(A.D.neutral p).ν = 0
  simp [hz]

private theorem regular_extension (p : Regular A.α) (f : (twistedHeight A.α).ac)
    (g : SchwartzBruhat (rationalPoints A.G))
    (hg : ∀ x, (twistedHeight A.α).height x = (twistedHeight A.α).height p.val → g x = f.val x) :
    (sourceChart A).almost.eval p ((sourceChart A).almost.classOf f) = A.D.normalized A.d p g := by
  let C := twistedHeight A.α
  let a := C.height p.val
  have he : C.slice a f = C.compactCut (HeightChart.point a) g := by
    apply Subtype.ext
    funext x
    change HeightChart.point a (C.height x) * f.val x = HeightChart.point a (C.height x) * g x
    by_cases hx : C.height x = a
    · rw [hg x hx]
    · simp [HeightChart.point, hx]
  change (sourceChart A).value p (C.slice a f) = (sourceChart A).value p g
  rw [he]
  erw [(sourceChart A).atHeight]
  change HeightChart.point a a * _ = _
  simp [HeightChart.point]

set_option maxHeartbeats 700000 in
theorem sourceExtensionLaws : SourceExtensionLaws := by
  intro F _ _ _ _ A C O
  refine ⟨⟨?_, geom_surjective A⟩, geom_finite A, ?_, ?_, ?_⟩
  · intro δ T h
    exact Subtype.ext ((geom_finite A δ).ext (geom_finite A T) (congrArg Subtype.val h))
  · intro δ S
    constructor
    · exact fun h f hf => h (C.includeTest f) hf
    · intro h f hf
      obtain ⟨Y, hy⟩ := restrict_cutSum A δ
      change δ.val (O.almost.classOf f) = 0
      rw [hy]
      change (restrictGeom A δ).val (cutSum A Y ((sourceChart A).almost.classOf f)) = 0
      rw [cutSum_class]
      apply h
      intro x hx
      change sliceSum A Y f x = 0
      erw [sliceSum_val]
      split
      · exact hf x hx
      · rfl
  · intro T
    obtain ⟨δ, rfl⟩ := geom_surjective A T
    exact ⟨δ.val, ⟨geom_finite A δ, rfl⟩, fun _ he => he.1.ext (geom_finite A δ) he.2⟩
  · intro p
    refine ⟨regular_geom A p, LinearMap.ext fun x => ?_, regular_extension A p⟩
    obtain ⟨f, rfl⟩ := A.tests.kernel.mkQ_surjective x
    exact regular_extension A p (C.includeTest f) f (fun _ _ => rfl)

end Langlands.Stabilization.Local.Weighted
