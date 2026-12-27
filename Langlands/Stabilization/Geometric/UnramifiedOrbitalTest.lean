import Langlands.Stabilization.Geometric.UnramifiedQuotientClasses

/-! # Tests normalized at an arbitrary point of the added-place group -/

noncomputable section
open Langlands.Global Langlands.TraceFormula.Ordinary.RationalTest
open Topology TopologicalSpace Set
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open OrbitalLift PlaceProjection
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GlobalKGroup.pointBorel GlobalKGroup.points_borel

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {V W : Finset (Place F)}

namespace PlaceProjection

variable {Z : GlobalCentralTorus G} {ζ : Z.Character}

def rightShift (t : ∀ j : G.Indices W, G.ComponentPoints W j) (p : G.Points W) :
    G.Points W := ⟨p.1,p.2 * t p.1⟩

theorem continuous_rightShift (t : ∀ j : G.Indices W, G.ComponentPoints W j) :
    Continuous (rightShift t) := by
  have h (j) : Continuous (fun y : G.ComponentPoints W j => y * t j) :=
    continuous_id.mul continuous_const
  exact continuous_sigma fun j => continuous_sigmaMk.comp (h j)

theorem rightShift_mem (t : ∀ j : G.Indices W, G.ComponentPoints W j) (f : finiteHecke ζ W) :
    f.val ∘ rightShift t ∈ finiteHecke ζ W := by
  obtain ⟨ef,lf,C,hC,cf⟩ := f.property
  refine ⟨?_,lf.comp_continuous (continuous_rightShift t),
    rightShift t⁻¹ '' C, hC.image (continuous_rightShift _), ?_⟩
  · intro j y z
    change f.val ⟨j, (Z.embedAt W j z * y) * t j⟩ = _ * f.val ⟨j,y * t j⟩
    rw [mul_assoc, ef]
  · rintro ⟨j,y⟩ hy
    have hx : rightShift t ⟨j,y⟩ ∈ closure (Function.support f.val) :=
      (continuous_rightShift t).closure_preimage_subset _ hy
    obtain ⟨z,hz⟩ := cf _ hx
    refine ⟨z,_,hz,?_⟩
    simp only [rightShift, Pi.inv_apply, mul_assoc, mul_inv_cancel, mul_one]

theorem exists_unit_at (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hζ : ζ.TrivialOnBoundedOutside V) (j : G.Indices W) (x : G.ComponentPoints W j) :
    ∃ f : finiteHecke ζ W, f.val ⟨j,x⟩ = 1 := by
  let t : ∀ i : G.Indices W, G.ComponentPoints W i := Function.update (fun _ => 1) j x⁻¹
  let f : finiteHecke ζ W := ⟨_, IntegralUnit.mem hv hw hζ⟩
  refine ⟨⟨_,rightShift_mem t f⟩, ?_⟩
  change IntegralUnit.value ζ W ⟨j,x * t j⟩ = 1
  rw [show t j = x⁻¹ from Function.update_self _ _ _, mul_inv_cancel]
  have h : Z.embedAt W j 1 * 1 ∈ IntegralUnit.box j := by
    rw [map_one, one_mul]
    exact (IntegralUnit.box j).one_mem
  rw [IntegralUnit.value_of_mem hv hw hζ _ h, map_one, Units.val_one]

end PlaceProjection

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    {j : G.Indices W} {x : G.ComponentPoints W j}

/-- A central multiply relating two points of the orbit is in the
class stabilizer, so it does not change the value of a test. -/
theorem value_on_fibre (f : finiteHecke ζ W)
    (hs : ∀ y g : G.ComponentPoints W j, ∀ z : q.globalKernel.Points W,
      q.globalKernel.embedAt W j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1)
    {a b : G.ComponentPoints W j} (hab : IsConj a b)
    (he : q.projectPoint (W := W) ⟨j,a⟩ = q.projectPoint (W := W) ⟨j,b⟩) :
    f.val ⟨j,b⟩ = f.val ⟨j,a⟩ := by
  have hp : q.pointsAt W j a = q.pointsAt W j b := eq_of_heq (Sigma.mk.inj he).2
  have hk : b * a⁻¹ ∈ (q.pointsAt W j).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hp, mul_inv_cancel]
  rw [q.pointsAt_ker] at hk
  obtain ⟨z,hz⟩ := hk
  have hz' : q.globalKernel.embedAt W j z * a = b := by rw [hz,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨g,hg⟩ := isConj_iff.mp hab
  have hζ := hs a g z (hz'.trans hg.symm)
  have hv := f.property.1 j a z
  rwa [hz', hζ, Units.val_one, inv_one, one_mul] at hv

/-- The image of the locus of value one on the ordinary conjugacy class. -/
def oneLocus (x : G.ComponentPoints W j) (f : finiteHecke ζ W) : Set (Q.Points W) :=
  (fun g : G.ComponentPoints W j => q.projectPoint (W := W) ⟨j,g * x * g⁻¹⟩) ''
    {g | f.val ⟨j,g * x * g⁻¹⟩ = 1}

theorem measurable_oneLocus (x : G.ComponentPoints W j) (f : finiteHecke ζ W) :
    MeasurableSet (q.oneLocus x f) := by
  let c (g : G.ComponentPoints W j) : G.Points W := ⟨j,g * x * g⁻¹⟩
  have hc : Continuous c := continuous_sigmaMk.comp
    ((continuous_id.mul continuous_const).mul continuous_id.inv)
  have hs := (f.property.2.1.isClosed_fiber 1).preimage hc
  have hσ := isSigmaCompact_univ.of_isClosed_subset hs (subset_univ _)
  obtain ⟨K,hK,h⟩ := hσ.image (q.continuous_projectPoint.comp hc)
  change MeasurableSet ((q.projectPoint ∘ c) '' (c ⁻¹' {p | f.val p = 1}))
  rw [← h]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

theorem mem_oneLocus (f : finiteHecke ζ W)
    (hs : ∀ y g : G.ComponentPoints W j, ∀ z : q.globalKernel.Points W,
      q.globalKernel.embedAt W j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1)
    {y : G.ComponentPoints W j} (hy : IsConj x y) :
    q.projectPoint (W := W) ⟨j,y⟩ ∈ q.oneLocus x f ↔ f.val ⟨j,y⟩ = 1 := by
  constructor
  · rintro ⟨g,hg,he⟩
    have h : IsConj x (g * x * g⁻¹) := isConj_iff.mpr ⟨g,rfl⟩
    exact (q.value_on_fibre f hs (h.symm.trans hy) he).trans hg
  · intro h
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact ⟨g,h,rfl⟩

end GlobalCentralExtension
end Langlands.Stabilization.Geometric
