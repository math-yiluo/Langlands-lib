import Langlands.Stabilization.Ordinary.Spectral.SourceJointRows
import Langlands.Stabilization.Ordinary.Spectral.RowFactorization

/-! # Replacement of one finite projection in a regular stable sum -/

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

variable {I : Type*} [DecidableEq I] {H : I → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] {E : Type*} [AddCommGroup E] [Module ℂ E]
  {v : I} {w : FiniteSlot V} {m : H v → (L.places.tests w.val).Test}

/-- A family of joint tests before restriction to the height domain. -/
structure Family (L : LeviMeasuredPlaces.{0,0} ζ K) (H : I → Type*) where
  full : (∀ i, H i) → L.fullSpace
  test : ∀ f, L.JointTest (full f)

/-- Changing the variable `v` changes only the finite factor at `w`. -/
structure Family.AtSlot (A : Family L H) (v : I) (w : FiniteSlot V)
    (m : H v → (L.places.tests w.val).Test) : Prop where
  at_slot : ∀ f, (A.test f).finite w = m (f v)
  off_slot : ∀ f y i, i ≠ w → (A.test (Function.update f v y)).finite i = (A.test f).finite i
  infinite : ∀ f y, (A.test (Function.update f v y)).joint = (A.test f).joint

/-- At an active local projection, identify the local row on the window.
Every requested local evaluation after the cut can replace it compatibly
with the height equation. Scalars can vary with both projections. -/
def Separates (C : ProjectionLifts L) (w : FiniteSlot V) (m : E → (L.places.tests w.val).Test)
    (e : E →ₗ[ℂ] E) (X : Submodule ℂ E) (σ : Set (E →ₗ[ℂ] ℂ)) : Prop :=
  ∀ δ : ζ.RegularStableClass V,
    (∀ y ∈ X, C.localValue w.val (componentsOf δ w.val) (m y) = 0) ∨
    ∃ τ ∈ σ, ∃ b : ℂ,
      (∀ y ∈ X, C.localValue w.val (componentsOf δ w.val) (m y) = b * τ y) ∧
      ∀ φ ∈ σ, ∃ s : StableProjection ζ V w.val,
        Joint (Function.update (componentsOf δ) w.val s) ∧
        ∃ c : ℂˣ, ∀ x, C.localValue w.val s (m x) = (c : ℂ) * φ (e x)

variable {C : ProjectionLifts L} {A : Family L H}
  {e : H v →ₗ[ℂ] H v} {X : Submodule ℂ (H v)} {σ : Set (H v →ₗ[ℂ] ℂ)}

private theorem rescale (r c : ℂˣ) (d x a : ℂ) :
    x * (d * a) = (d * ((↑r : ℂ) * c)⁻¹) * ((r : ℂ) * (c * x * a)) := by
  rw [show (r : ℂ) * (c * x * a) = ((r : ℂ) * c) * (x * a) by ring,
    mul_assoc d, inv_mul_cancel_left₀ (mul_ne_zero r.ne_zero c.ne_zero)]
  ring

/-- A joint replacement realizes a scalar multiple of a single global row
with the same complementary factor. -/
theorem Separates.factors (h : C.Separates w m e X σ) (ha : A.AtSlot v w m)
    (hV : ∀ z : InfinitePlace F, Sum.inl z ∈ V)
    (p : MultilinearMap ℂ H E) (R : ζ.RegularStableClass V → E →ₗ[ℂ] ℂ)
    (hr : ∀ δ, ∃ r : ℂˣ, ∀ f, R δ (p f) = (r : ℂ) * C.value (A.test f) (componentsOf δ)) :
    FactorsOn p R v e X σ := by
  intro δ
  obtain ⟨r,hrδ⟩ := hr δ
  have hsplit (f : ∀ i, H i) (y : H v) : R δ (p (Function.update f v y)) =
      (r : ℂ) * (C.localValue w.val (componentsOf δ w.val) (m y) *
        C.complementary (A.test f) (componentsOf δ) w) := by
    rw [hrδ, C.split_value _ _ w, ha.at_slot, Function.update_self,
      C.complementary_eq _ _ (J' := A.test f) (r := componentsOf δ) w
        (ha.off_slot f y) (ha.infinite f y) (fun _ _ => rfl)]
  rcases h δ with hz | ⟨τ,hτ,b,hb,hs⟩
  · left
    intro y hy f
    rw [hsplit, hz y hy, zero_mul, mul_zero]
  right
  refine ⟨τ,hτ,fun f => ((r : ℂ) * b) * C.complementary (A.test f) (componentsOf δ) w, ?_, ?_⟩
  · intro y hy f
    simp only [hsplit, hb y hy]
    ac_rfl
  intro φ hφ
  obtain ⟨s,hj,c,hc⟩ := hs φ hφ
  obtain ⟨ε,hε⟩ := joint_surjective hV _ hj
  obtain ⟨q,hq⟩ := hr ε
  let d := ((r : ℂ) * b) * ((q : ℂ) * c)⁻¹
  refine ⟨d • R ε, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ε)), ?_⟩
  intro f
  have he : C.complementary (A.test f) (componentsOf ε) w =
      C.complementary (A.test f) (componentsOf δ) w := by
    refine C.complementary_eq _ _ w (fun _ _ => rfl) rfl fun i hi => ?_
    rw [hε, Function.update_of_ne hi]
  have hw : componentsOf ε w.val = s := by rw [hε, Function.update_self]
  rw [LinearMap.smul_apply, smul_eq_mul, hq, C.split_value _ _ w, he, hw, ha.at_slot, hc]
  exact rescale q c _ _ _

variable {P : HaarFamily W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
  {N : D.RegularNormalization}

theorem factors_regular (C : ProjectionLifts (P.measuredPlaces K frame hζ))
    (A : Family (P.measuredPlaces K frame hζ) H)
    (m : H v → ((P.measuredPlaces K frame hζ).places.tests w.val).Test)
    (hw : P.OnLifts N) (ha : A.AtSlot v w m) (hs : C.Separates w m e X σ)
    (p : MultilinearMap ℂ H E) (realize : E →ₗ[ℂ] T.space)
    (hp : ∀ f, (P.measuredPlaces K frame hζ).restrictHeight (A.full f) = (realize (p f)).val) :
    FactorsOn p (fun δ => (D.regularStableSum δ).comp realize) v e X σ := by
  apply hs.factors ha T.arch
  intro δ
  obtain ⟨r,hr⟩ := C.regular_value δ hw
  refine ⟨r⁻¹, fun f => ?_⟩
  have hm : (P.measuredPlaces K frame hζ).restrictHeight (A.full f) ∈ T.space :=
    (hp f).symm ▸ (realize (p f)).property
  have h := hr _ (A.test f) hm
  rw [show (⟨_,hm⟩ : T.space) = realize (p f) from Subtype.ext (hp f)] at h
  rw [LinearMap.comp_apply, h, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ r.ne_zero]

end ProjectionLifts
end Langlands.Stabilization.Ordinary.Spectral
