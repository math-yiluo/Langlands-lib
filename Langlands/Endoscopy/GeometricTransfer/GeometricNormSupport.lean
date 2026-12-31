import Langlands.Endoscopy.GeometricTransfer.TwistedTraceSupport
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Stabilization.Descent.NormParametersProof

/-! # Semisimple supports above a geometric norm class -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.GeometricNorm
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Stabilization.Descent

universe u
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H}
local notation "K" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

/-- Rational semisimple points in a specified geometric class. -/
def source (α : G ≅ G) (p : rationalPoints (geometricGroup G)) : Set (rationalPoints G) :=
  {x | TwistedSemisimple α x ∧ ∃ g, (rationalTwist (geometricTwist α)).conj g p = up G x}

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ)
  (p : rationalPoints (geometricGroup G))

/-- All rational semisimple target points corresponding to the given geometric point. -/
def target : Set (rationalPoints H) :=
  {y | TwistedSemisimple θ y ∧ N.chart.Related (up H y) p}

theorem target_conjugate {x y : rationalPoints H} (hx : x ∈ target N p)
    (hy : TwistedSemisimple θ y) (h : geometricConjugate θ x y) : y ∈ target N p := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨t, a, b, ha, hb⟩ := hx.2
  refine ⟨hy, t, a, b * g, ha, ?_⟩
  rw [TwistedSpace.conj_mul, hb]
  exact hg

theorem target_of_related {x : rationalPoints G} (hx : x ∈ source α p)
    {y : rationalPoints H} (hy : TwistedSemisimple θ y) (h : N.Related y x) :
    y ∈ target N p := by
  obtain ⟨g, hg⟩ := hx.2
  obtain ⟨t, a, b, ha, hb⟩ := h
  refine ⟨hy, t, a * g⁻¹, b, ?_, hb⟩
  rw [TwistedSpace.conj_mul, ha, ← hg, ← TwistedSpace.conj_mul, mul_inv_cancel]
  exact ((rationalTwist _).centralizer _).one_mem

variable [CharZero F]

theorem source_of_related {y : rationalPoints H} (hy : y ∈ target N p)
    {x : rationalPoints G} (hx : TwistedSemisimple α x) (h : N.Related y x) :
    x ∈ source α p := ⟨hx, normClass _ _ _ _ N.chart N.weyl _ _ _ hy.2 h⟩

theorem related_iff {x : rationalPoints G} {y : rationalPoints H} (hx : TwistedSemisimple α x)
    (hy : TwistedSemisimple θ y) (h : N.Related y x) :
    x ∈ source α p ↔ y ∈ target N p :=
  ⟨fun h' => target_of_related N p h' hy h, fun h' => source_of_related N p h' hx h⟩

variable (ha : FiniteGeometricOuterOrder α)

omit [IsAffineHom G.X.hom] in
include ha in
theorem mem_source (hG : IsConnectedReductive G) (D : TwistedTrace.Coordinates α)
    (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p)
    {x : rationalPoints G} (hx : TwistedSemisimple α x) :
    x ∈ source α p ↔ D.value x = D.traces.value p := by
  have h := hG.baseChange_toAlgebraicClosure
  have := h.smooth
  have := h.isAffineHom
  have : IsAffine (geometricGroup G).X.left := isAffine_of_isAffineHom (geometricGroup G).X.hom
  change TwistedSemisimple α x ∧ _ ↔ D.traces.value (rationalExtend F K G x) = _
  rw [and_iff_right hx, eq_comm, D.traces.eq_iff_conj h hp
    (TwistedTrace.Coordinates.closed hG ha hx), rationalExtend_eq_baseChangeBasePoint]

omit [IsAffineHom G.X.hom] in
include ha in
theorem source_fiber (hG : IsConnectedReductive G) (D : TwistedTrace.Coordinates α)
    (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p) :
    D.value ⁻¹' {D.traces.value p} = overSemisimple α (source α p) :=
  (D.jordan hG).preimage fun _ hx => mem_source p ha hG D hp hx

include ha in
theorem finite_image {P : Type*} (f : rationalPoints (geometricGroup H) → P)
    (hf : ∀ g x, f ((rationalTwist (geometricTwist θ)).conj g x) = f x) :
    ((f ∘ up H) '' target N p).Finite := by
  have hs := normParametersFinite K _ _ _ _ N.chart ha p
  refine (hs.image (fun u => f (N.chart.targetT u * N.chart.e'))).subset ?_
  rintro _ ⟨y, ⟨_, t, a, b, ha', hb⟩, rfl⟩
  refine ⟨N.chart.ξPoints t, ⟨t, a, rfl, ha'⟩, ?_⟩
  rw [Function.comp_apply, ← hb, hf]

include ha in
theorem finite_traces (D : TwistedTrace.Coordinates θ) :
    (D.value '' target N p).Finite := by
  have he : D.value = D.traces.value ∘ up H := by
    funext x i
    change (D.traces.test i).value (rationalExtend F K H x) = _
    rw [rationalExtend_eq_baseChangeBasePoint]
    rfl
  rw [he]
  exact finite_image N p ha _ fun g x => funext fun i => (D.traces.test i).conj g x

include ha in
theorem finite_classes (hH : IsConnectedReductive H) (hθ : FiniteGeometricOuterOrder θ) :
    ∃ R ⊆ target N p, R.Finite ∧ ∀ y,
      y ∈ target N p ↔ TwistedSemisimple θ y ∧ ∃ r ∈ R, geometricConjugate θ r y := by
  let D := TwistedTrace.coordinates hH θ
  obtain ⟨R, hR, hfin, he⟩ := (Set.exists_subset_image_finite_and
    (f := D.value) (s := target N p) (p := fun Y => Y = D.value '' target N p)).mp
      ⟨_, Set.Subset.rfl, finite_traces N p ha D, rfl⟩
  refine ⟨R, hR, hfin, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨r, hr, e⟩ := he.symm.subset (mem_image_of_mem D.value hy)
    exact ⟨hy.1, r, hr, (D.eq_iff hH hθ (hR hr).1 hy.1).mp e⟩
  · rintro ⟨hy, r, hr, h⟩
    exact target_conjugate N p (hR hr) hy h

end Langlands.Endoscopy.GeometricTransfer.GeometricNorm
