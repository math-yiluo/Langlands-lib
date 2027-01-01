import Langlands.Stabilization.Ordinary.Spectral.SourceJointSeparation
import Langlands.Stabilization.Geometric.FullFibreAssembly

/-! # Height-compatible substitution by measured local fibres -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open GeometricTests OrbitalLift Langlands.TraceFormula.Ordinary.RationalTest RegularOrbit
open LeviMeasuredPlaces
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {W : GlobalCentralTorus G}
  {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
  {L : LeviMeasuredPlaces.{0,0} ζ K} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

namespace ProjectionLifts
open HaarFamily StableShift

variable {P : HaarFamily W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
  {N : D.RegularNormalization} {i : V} {δ : ζ.RegularStableClass V}
local notation "ℒ" => P.measuredPlaces K frame hζ

/-- The sum of the ordinary integrals in a measured local fibre. -/
def reading (r : P.Fibre i) (f : (G.localGroup i.val).toMultipleGroup.points → ℂ) : ℂ :=
  stableSum (M := G) i r.x r.m f

private def picked (C : ProjectionLifts L) (δ : ζ.RegularStableClass V) (i : V)
    (a : ↥(factors δ i)) : (G.localGroup i.val).toMultipleGroup.points :=
  let u := L.argument i (C.index i (componentsOf δ i) a)
  ⟨u.j, u.y⟩

private theorem projection_value (C : ProjectionLifts (ℒ)) (hw : P.OnLifts N)
    (a : ↥(factors δ i)) (f : ((ℒ).places.tests i).Test) :
    projectionIntegral (P.regularImages N hw) i (componentsOf δ i) ((ℒ).places.embed i f) =
      (ζ.localCharacter i.val (offset (W.localTorus i.val) (picked C δ i a)) : ℂ) *
        C.localValue i (componentsOf δ i) f := by
  have ha : Occurs δ i (picked C δ i a) :=
    occurs_iff_mem.mpr ⟨a,C.mem i (componentsOf δ i) a⟩
  unfold projectionIntegral localValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hrel : Rel (W.localTorus i.val) 1 (picked C δ i a) (picked C δ i b) :=
    Rel.one (C.coherent i (componentsOf δ i) a b)
  have hm := HaarFamily.factor_normalized hw (C.choice δ) i b
  have hp : picked C δ i b ∈ b.val := C.mem i (componentsOf δ i) b
  rw [ordinaryValue_eq (P.regularImages N hw) i (componentsOf δ i) T.arch b hp hm
    ((ℒ).places.heckeFactor i f), (hrel.offset_eq ha.free).trans (one_mul _)]
  exact congrArg (_ * ·) ((ℒ).local_value i (C.index i (componentsOf δ i) b) f).2

/-- The local choice and any measured fibre over the same projection
can differ by a central character scalar independent of the test. -/
theorem localValue_fibre (C : ProjectionLifts (ℒ)) (hw : P.OnLifts N)
    (r : P.Fibre i) (hr : Occurs δ i r.point) :
    ∃ b : ℂˣ, ∀ f, C.localValue i (componentsOf δ i) f =
      (b : ℂ) * reading r ((ℒ).places.embed i f) := by
  obtain ⟨a,_⟩ := occurs_iff_mem.mp hr
  let z := ζ.localCharacter i.val (offset (W.localTorus i.val) (picked C δ i a))
  let t := ζ.localCharacter i.val (offset (W.localTorus i.val) r.point)
  refine ⟨z⁻¹ * t, fun f => ?_⟩
  have he : (z : ℂ) * C.localValue i (componentsOf δ i) f =
      (t : ℂ) * reading r ((ℒ).places.embed i f) :=
    (projection_value C hw a f).symm.trans
      (projection_sum (P.regularImages N hw) T.arch i hr r.reps r.compatible
        ((ℒ).places.heckeFactor i f))
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, ← he, inv_mul_cancel_left₀ z.ne_zero]

/-- A local condition on the quotient height at a global component index. -/
def SameLevel (i : V) (k : G.Index) (x : G.factorPoints k i.val) (r : P.Fibre i) : Prop :=
  ∃ y : G.factorPoints k i.val, RelatedAt W i r.point ⟨G.indices V k i,y⟩ ∧
    W.quotientHeight k (G.localHeight k i.val y).toAdd =
      W.quotientHeight k (G.localHeight k i.val x).toAdd

/-- Substitute a measured fibre at one place of a regular global class.
Matching the local height modulo the centre suffices. -/
theorem replace_fibre (hp : P.RegularImages ζ) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (k : G.Index) (x : W.domain V (G.indices V k))
    (hx : ∀ j : V, Occurs δ j ⟨G.indices V k j,x.val j⟩)
    (r : P.Fibre i) (hr : SameLevel i k (x.val i) r) :
    ∃ ε : ζ.RegularStableClass V, Occurs ε i r.point ∧
      componentsOf ε = Function.update (componentsOf δ) i (componentsOf ε i) := by
  choose A hA using fun j => P.fibre_of_occurs hp hV (hx j)
  let B := Function.update A i r
  have hi : B i = r := Function.update_self ..
  have hj (j : V) (h : j ≠ i) : (B j).point = ⟨G.indices V k j,x.val j⟩ := by
    rw [show B j = A j from Function.update_of_ne h _ _, hA]
  have hl (j : V) : FibreLevel k x j (B j) := by
    by_cases h : j = i
    · subst j
      rw [hi]
      exact hr
    refine ⟨x.val j, ?_, rfl⟩
    rw [hj j h]
    exact ⟨1,Rel.refl _ _⟩
  obtain ⟨ε,hε⟩ := (jointFibre_iff_height ζ hV B).mpr (fibre_domain hV B k x hl)
  refine ⟨ε, hi ▸ hε i, ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
  rw [Function.update_of_ne h]
  have ho := hε j
  rw [hj j h] at ho
  exact Subtype.ext (equal_of_common_point hV ho (hx j))

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {X : Submodule ℂ E} {σ : Set (E →ₗ[ℂ] ℂ)} {w : FiniteSlot V}

/-- Local comparison on a window. At any active height every row must
be realized on the full input space by a fibre of that same level. -/
def FibreRows (P : HaarFamily W V) (i : V)
    (u : E → (G.localGroup i.val).toMultipleGroup.points → ℂ)
    (X : Submodule ℂ E) (σ : Set (E →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (k : G.Index) (x : G.factorPoints k i.val) (r : P.Fibre i),
    r.point = ⟨G.indices V k i,x⟩ →
    (∀ y ∈ X, reading r (u y) = 0) ∨
    ∃ τ ∈ σ, ∃ b : ℂ, (∀ y ∈ X, reading r (u y) = b * τ y) ∧
      ∀ φ ∈ σ, ∃ s : P.Fibre i, SameLevel i k x s ∧
        ∃ c : ℂˣ, ∀ y, reading s (u y) = (c : ℂ) * φ y

theorem FibreRows.separates (C : ProjectionLifts (ℒ)) (hw : P.OnLifts N)
    {m : E → ((ℒ).places.tests w.val).Test}
    (h : FibreRows P w.val (fun y => (ℒ).places.embed w.val (m y)) X σ)
    {e : E →ₗ[ℂ] E} (he : ∀ φ ∈ σ, ∀ y, φ (e y) = φ y) :
    C.Separates w m e X σ := by
  intro δ
  obtain ⟨c,hc⟩ := δ.nonempty
  obtain ⟨_,j,x,_,hx,_⟩ := c.property
  obtain ⟨k,rfl⟩ := G.onto V j
  have ho (i : V) : Occurs δ i ⟨G.indices V k i,x.val i⟩ := by
    have hm : (⟨_,x.val⟩ : G.Points V) ∈ c.val := by rw [hx]; exact W.mem_orbit _ _ _
    exact ⟨c,hc,_,hm,rfl⟩
  have hp := P.regularImages N hw
  obtain ⟨r,hr⟩ := P.fibre_of_occurs hp T.arch (ho w.val)
  have hr' : Occurs δ w.val r.point := by rw [hr]; exact ho w.val
  obtain ⟨a,ha⟩ := C.localValue_fibre hw r hr'
  rcases h k (x.val w.val) r hr with hz | ⟨τ,hτ,b,hb,hs⟩
  · left
    intro y hy
    rw [ha, hz y hy, mul_zero]
  right
  refine ⟨τ,hτ,(a : ℂ) * b,fun y hy => ?_,?_⟩
  · rw [ha, hb y hy, mul_assoc]
  intro φ hφ
  obtain ⟨s,hl,d,hd⟩ := hs φ hφ
  obtain ⟨ε,hε,heq⟩ := replace_fibre hp T.arch k x ho s hl
  obtain ⟨t,ht⟩ := C.localValue_fibre hw s hε
  refine ⟨componentsOf ε w.val, heq ▸ joint_components ε, t * d, fun y => ?_⟩
  rw [ht, hd, he φ hφ, Units.val_mul, mul_assoc]

end ProjectionLifts
end Langlands.Stabilization.Ordinary.Spectral
