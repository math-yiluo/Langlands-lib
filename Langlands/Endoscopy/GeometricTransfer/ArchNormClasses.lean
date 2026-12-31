import Langlands.Endoscopy.GeometricTransfer.GeometricNormSupport
import Langlands.Endoscopy.GeometricTransfer.ArchTracePartition

/-! # Complex trace parameters over a geometric norm class -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer ArchIntegrals
open scoped SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [RCLike F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H}

namespace TwistedTrace.Coordinates
variable (D : Coordinates α) (e : Embedding F)

/-- The same complex trace functions on all geometric points. -/
def atGeometric (p : rationalPoints (geometricGroup G)) : Fin D.size → ℂ :=
  e.map ∘ D.traces.value p

theorem atGeometric_eq {p q : rationalPoints (geometricGroup G)} :
    D.atGeometric e p = D.atGeometric e q ↔ D.traces.value p = D.traces.value q :=
  ⟨fun h => funext fun i => e.map.injective (congrFun h i), fun h => congrArg (e.map ∘ ·) h⟩

theorem atGeometric_conj (g p) :
    D.atGeometric e ((rationalTwist (geometricTwist α)).conj g p) = D.atGeometric e p :=
  (D.atGeometric_eq e).mpr (funext fun i => (D.traces.test i).conj g p)

theorem atGeometric_rational (x : rationalPoints G) :
    D.atGeometric e (baseChangeBasePoint (toAlgebraicClosure F) G x) = D.complexValue e x := by
  change _ = D.atGeometric e (GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G x)
  rw [rationalExtend_eq_baseChangeBasePoint]

variable (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)

include hG ha in
theorem finite_src (R : ∀ x, TwistedSemisimple α x → OrbitRepresentatives α (geometricClass α x))
    (c : Fin D.size → ℂ) : FiniteOrbits (rationalTwist α) (D.complexValue e ⁻¹' {c}) := by
  by_cases hc : c ∈ range (D.complexValue e)
  · obtain ⟨x, rfl⟩ := hc
    rw [(jordanParameter_iff hG α _).mp (D.complexValue_jordan e hG) x]
    let s := jordanBase hG α x
    have hs : TwistedSemisimple α s := (jordanBase_spec hG α x).1
    have he : D.complexValue e ⁻¹' {D.complexValue e s} = overSemisimple α (geometricClass α s) :=
      (D.complexValue_jordan e hG).preimage fun _ hy =>
        (D.mem_class hG ha hs hy).trans (D.complexValue_eq e).symm
    rw [he]
    exact (R s hs).finiteOrbits
  · exact ⟨∅, finite_empty, fun x hx => (hc ⟨x, hx⟩).elim⟩

end TwistedTrace.Coordinates

namespace GeometricNorm
variable (p : rationalPoints (geometricGroup G)) (hG : IsConnectedReductive G)
  (ha : FiniteGeometricOuterOrder α) (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p)

include hG ha hp in
theorem complex_mem_source (D : TwistedTrace.Coordinates α) (e : TwistedTrace.Embedding F)
    {x : rationalPoints G} (hx : TwistedSemisimple α x) :
    x ∈ source α p ↔ D.complexValue e x = D.atGeometric e p :=
  (mem_source p ha hG D hp hx).trans
    ⟨fun h => congrArg (e.map ∘ ·) h, fun h => funext fun i => e.map.injective (congrFun h i)⟩

include hG ha hp in
theorem source_support [IsAffine G.X.left] (D : TwistedTrace.Coordinates α)
    (e : TwistedTrace.Embedding F) :
    SupportParameter α (source α p) (D.complexValue e) {D.atGeometric e p} :=
  ⟨D.continuous e, fun h => D.complexValue_geometric e h,
    (D.complexValue_jordan e hG).preimage fun _ hx => complex_mem_source p hG ha hp D e hx⟩

/-- One class if it meets the component and the empty presentation otherwise. -/
def sourceClasses (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p) : TraceClasses α (source α p) := by
  classical
  by_cases h : (source α p).Nonempty
  · let x := h.choose
    have hx : x ∈ source α p := h.choose_spec
    let D := TwistedTrace.coordinates hG α
    refine ⟨hG, ha, {x}, finite_singleton _, by simpa using hx.1, fun y => ?_⟩
    rw [exists_mem_singleton]
    constructor
    · intro hy
      exact ⟨hy.1, (D.eq_iff hG ha hx.1 hy.1).mp (((mem_source p ha hG D hp hx.1).mp hx).trans
        ((mem_source p ha hG D hp hy.1).mp hy).symm)⟩
    · rintro ⟨hy, he⟩
      exact (mem_source p ha hG D hp hy).mpr ((D.geometric he).trans
        ((mem_source p ha hG D hp hx.1).mp hx))
  · exact ⟨hG, ha, ∅, finite_empty, by simp, fun y => by simp [not_nonempty_iff_eq_empty.mp h]⟩

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A presentation indexing the distribution sums on the endoscopic side. -/
def targetClasses (N : NormData α θ) (ha : FiniteGeometricOuterOrder α)
    (hH : IsConnectedReductive H) (hθ : FiniteGeometricOuterOrder θ) :
    TraceClasses θ (target N p) := by
  let h := finite_classes N p ha hH hθ
  exact ⟨hH, hθ, h.choose, h.choose_spec.2.1, fun _ hr => (h.choose_spec.1 hr).1,
    h.choose_spec.2.2⟩

end GeometricNorm
end Langlands.Endoscopy.GeometricTransfer
