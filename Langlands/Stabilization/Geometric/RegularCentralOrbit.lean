import Langlands.Stabilization.Geometric.RegularHeightOrbits
import Langlands.Stabilization.Geometric.RegularCentralShifts
import Langlands.Stabilization.Geometric.Descent.CentralPeriod
import Langlands.Stabilization.Geometric.LeviComponentEmbedding

/-! Closed regular orbits with the central translation parameter retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.QuotientIntegration Langlands.Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.PointTopology _root_.AlgebraicGeometry Topology
open scoped Classical CategoryTheory.MonObj Pointwise

universe u
namespace Langlands.Stabilization.Geometric.OrbitalLift
open GeometricTests Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitT2 orbitLC orbitSnd Descent.CentralPeriod.localTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V} {x : W.domain V j}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hx : W.RegularModTorus (⟨j,x.val⟩ : M.Points V))

theorem center_closedEmbedding (W : GlobalCentralTorus M) (V : Finset (Place F)) (j : M.Indices V) :
    IsClosedEmbedding (W.embedAt V j) := by
  have he (v : V) : IsClosedEmbedding (rationalPoints.map ((W.localTorus v.val).embed (j v))) := by
    let C := (M.localGroup v.val).component (j v)
    let := C.reductive.isAffineHom
    let := isAffine_of_isAffineHom C.G.X.hom
    let : IsAffine (W.localTorus v.val).Z.X.left := (W.localTorus v.val).induced.isAffine
    have : IsClosedImmersion ((W.localTorus v.val).embed (j v)).hom.hom.left :=
      (W.localTorus v.val).closed _
    exact isClosedEmbedding_rationalPointMap (AtPlace F v.val) ((W.localTorus v.val).embed (j v)).hom.hom
  exact IsClosedEmbedding.piMap he

/-- The central and ordinary orbit parameters on a single component. -/
def centralOrbit (x : W.domain V j) (p : W.Points V × OrbitSpace x) : W.domain V j :=
  (⟨W.embedAt V j p.1,(centralHeight W).2.2.2 V j p.1⟩ : W.domain V j) *
    twistedOrbitFunction (MonoidHom.id _) x id p.2

theorem centralOrbit_mk (x : W.domain V j) (z : W.Points V) (g : W.domain V j) :
    (centralOrbit x (z,Quotient.mk _ g)).val = W.embedAt V j z * (g⁻¹ * x * g).val := rfl

include hV hx in
theorem centralOrbit_proper : IsProperMap (centralOrbit x) := by
  have hr := height_closedEmbedding hV (x := x) (fun v => (hx v).1)
  have he := (closed_domain W V j).isClosedEmbedding_subtypeVal.comp hr
  have hz := center_closedEmbedding W V j
  have hc : Continuous (centralOrbit x) :=
    ((hz.continuous.comp continuous_fst).subtype_mk _).mul (hr.continuous.comp continuous_snd)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun A hA => ?_⟩
  obtain ⟨B,hB,hb⟩ := height_bound (x := x) (fun v => (hx v).1)
    (hA.image (continuous_sigmaMk (σ := fun i => ↥(W.domain V i)) (i := j)))
  have hzB := hz.isCompact_preimage ((hA.image continuous_subtype_val).mul hB.inv)
  refine (hzB.prod (he.isCompact_preimage hB)).of_isClosed_subset (hA.isClosed.preimage hc) ?_
  rintro ⟨z,q⟩
  induction q using Quotient.inductionOn with
  | h g =>
    intro ha
    let y := centralOrbit x (z,Quotient.mk _ g)
    have hy : y ∈ A := ha
    have hy' : y.val = W.embedAt V j z * (g⁻¹ * x * g).val := rfl
    have hm := hb g y ⟨y,hy,rfl⟩ z⁻¹ (by rw [map_inv,hy',inv_mul_cancel_left])
    exact ⟨⟨y.val,⟨y,hy,rfl⟩,_,Set.inv_mem_inv.mpr hm,by simp only [hy',mul_inv_cancel_right]⟩,hm⟩

include hV hx in
theorem centralOrbit_closedEmbedding : IsClosedEmbedding (centralOrbit x) := by
  have h := centralOrbit_proper hV hx
  refine .of_continuous_injective_isClosedMap h.continuous ?_ h.isClosedMap
  have rel (p : W.Points V × OrbitSpace x) (v : V) : StableShift.Rel (W.localTorus v.val) (p.1 v)
      ⟨j v,(centralOrbit x p).val v⟩ ⟨j v,x.val v⟩ := by
    obtain ⟨z,q⟩ := p
    induction q using Quotient.inductionOn with
    | h g =>
      simpa only [centralOrbit_mk,Subgroup.coe_mul,Subgroup.coe_inv,Pi.mul_apply,Pi.inv_apply,
        MulAut.conj_apply,inv_inv] using! StableShift.Rel.of_conj (W.localTorus v.val) (j v)
          (x.val v) (g.val v)⁻¹ (z v)
  intro p p' e
  have ez : p.1 = p'.1 := by
    funext v
    have r := rel p v
    rw [e] at r
    exact inv_inj.mp (r.symm.unique (rel p' v).symm (StableShift.free_at hx v))
  refine Prod.ext ez ((height_closedEmbedding hV (x := x) (fun v => (hx v).1)).injective ?_)
  have ev := congrArg Subtype.val e
  simp only [centralOrbit,Subgroup.coe_mul,ez] at ev
  exact Subtype.ext (mul_left_cancel ev)

theorem centralOrbit_range (x : W.domain V j) :
    Set.range (fun p => (⟨j,(centralOrbit x p).val⟩ : M.Points V)) = W.orbit (W.domain V) j x.val := by
  ext y
  constructor
  · rintro ⟨⟨z,q⟩,rfl⟩
    induction q using Quotient.inductionOn with
    | h g =>
      refine ⟨z,g⁻¹,?_⟩
      simp only [centralOrbit_mk,MulAut.conj_apply,Subgroup.coe_inv,Subgroup.coe_mul,inv_inv]
  · rintro ⟨z,g,rfl⟩
    refine ⟨(z,Quotient.mk _ g⁻¹),?_⟩
    simp only [centralOrbit_mk,MulAut.conj_apply,Subgroup.coe_inv,Subgroup.coe_mul,inv_inv]

include hV hx in
theorem centralOrbit_closed : IsClosed (W.orbit (W.domain V) j x.val) := by
  rw [← centralOrbit_range x]
  exact (IsClosedEmbedding.sigmaMk.comp ((closed_domain W V j).isClosedEmbedding_subtypeVal.comp
    (centralOrbit_closedEmbedding hV hx))).isClosed_range

end Langlands.Stabilization.Geometric.OrbitalLift
