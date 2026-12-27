import Langlands.Stabilization.Geometric.OrbitalClopenMeasures
import Langlands.Stabilization.Geometric.UnipotentHeckeUnits
import Langlands.Stabilization.Geometric.Descent.LocalClassFibre
import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit

/-! # Borel conjugacy classes for the added-place orbital integrals -/

noncomputable section
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory TopologicalSpace Topology Set
open scoped Classical CategoryTheory.MonObj ValuativeRel
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Descent OrbitalLift PlaceProjection
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {W : Finset (Place F)}

namespace GlobalKGroup

@[instance_reducible] def pointBorel (Q : GlobalKGroup F) (W : Finset (Place F)) :
    MeasurableSpace (Q.Points W) :=
  borel _

attribute [local instance] pointBorel

theorem points_borel (Q : GlobalKGroup F) (W : Finset (Place F)) : BorelSpace (Q.Points W) :=
  ⟨rfl⟩

attribute [local instance] points_borel

theorem points_secondCountable (Q : GlobalKGroup F) (W : Finset (Place F)) :
    SecondCountableTopology (Q.Points W) := by
  let : Finite Q.Index := Q.finite
  let : Finite (Q.Indices W) := Finite.of_surjective _ (Q.onto W)
  infer_instance

theorem points_zeroDimensional (Q : GlobalKGroup F)
    (hw : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ W) :
    ZeroDimensionalSpace (Q.Points W) := by
  have h (j : Q.Indices W) (v : W) :
      TotallyDisconnectedSpace ((Q.localGroup v.val).component (j v)).points := by
    rcases v with ⟨w|q,hq⟩
    · exact (hw w hq).elim
    · let : ValuativeRel (AtPlace F (.inr q)) := FiniteCompletion.valuativeRel q
      let : IsNonarchimedeanLocalField (AtPlace F (.inr q)) :=
        FiniteCompletion.isNonarchimedeanLocalField q
      exact component_disconnected _
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => IsClopen.isOpen hu) ?_
  rintro ⟨j,x⟩ U hx hu
  let := h j
  obtain ⟨B,hB,hxB,hBU⟩ := exists_isClopen_mem_of_isOpen
    (hu.preimage (continuous_sigmaMk (i := j))) (show x ∈ Sigma.mk j ⁻¹' U from hx)
  exact ⟨Sigma.mk j '' B, ⟨isClosedMap_sigmaMk _ hB.isClosed, isOpenMap_sigmaMk _ hB.isOpen⟩,
    mem_image_of_mem _ hxB, image_subset_iff.mpr hBU⟩

/-- Record the component together with the ordinary conjugacy class. -/
def classAt (p : Q.Points W) : LocalComponentClasses Q W := ⟨p.1, ConjClasses.mk p.2⟩

theorem class_measurable (p : Q.Points W) :
    MeasurableSet {y : Q.Points W | classAt y = classAt p} := by
  obtain ⟨j,x⟩ := p
  let c (g : Q.ComponentPoints W j) : Q.Points W := ⟨j, g * x * g⁻¹⟩
  have hc : Continuous c := continuous_sigmaMk.comp
    ((continuous_id.mul continuous_const).mul continuous_id.inv)
  have he : {y : Q.Points W | classAt y = classAt (Q := Q) (W := W) ⟨j,x⟩} = range c := by
    ext ⟨k,y⟩
    constructor
    · intro h
      have hkj : k = j := congrArg Sigma.fst h
      subst k
      have hxy : ConjClasses.mk x = ConjClasses.mk y := eq_of_heq (Sigma.mk.inj h.symm).2
      obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
      exact ⟨g,congrArg (Sigma.mk j) hg⟩
    · rintro ⟨g,hg⟩
      rw [← hg]
      exact congrArg (Sigma.mk j) (ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨g,rfl⟩).symm)
  obtain ⟨K,hK,h⟩ := isSigmaCompact_range hc
  rw [he, ← h]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

end GlobalKGroup

namespace GlobalCentralExtension

attribute [local instance] GlobalKGroup.pointBorel GlobalKGroup.points_borel
  GlobalKGroup.points_secondCountable

variable (q : GlobalCentralExtension G Q)

def projectPoint (p : G.Points W) : Q.Points W :=
  ⟨q.indicesAt W p.1,q.pointsAt W p.1 p.2⟩

theorem continuous_projectPoint : Continuous (q.projectPoint (W := W)) := by
  have hp (j : G.Indices W) : Continuous (q.pointsAt W j) := by
    refine continuous_pi fun v => ?_
    exact (Component.continuous_onPoints ((q.localExtension v.val).map (j v))).comp
      (continuous_apply v)
  exact continuous_sigma fun j => continuous_sigmaMk.comp (hp j)

/-- The quotient conjugacy class associated to a bounded class modulo
the central torus. -/
def quotientClass (k : ↥(q.globalKernel.BoundedClasses W)) : Set (Q.Points W) :=
  {p | GlobalKGroup.classAt p = projectClass q k.property.2.choose}

theorem quotientClass_measurable (k : ↥(q.globalKernel.BoundedClasses W)) :
    MeasurableSet (q.quotientClass k) :=
  GlobalKGroup.class_measurable (q.projectPoint k.property.2.choose)

theorem mem_quotientClass (k : ↥(q.globalKernel.BoundedClasses W)) (p : G.Points W) :
    q.projectPoint p ∈ q.quotientClass k ↔ p ∈ k.val := by
  obtain ⟨j,x,h⟩ := k.property.1
  have hx := h.le k.property.2.choose_spec.1
  change projectClass q p = projectClass q k.property.2.choose ↔ _
  rw [projectClass_of_mem_orbit q hx, projectClass_eq_iff_mem_orbit, h]

theorem quotientClass_disjoint :
    Pairwise (fun i j : ↥(q.globalKernel.BoundedClasses W) =>
      Disjoint (q.quotientClass i) (q.quotientClass j)) := by
  intro i j hij
  refine disjoint_left.mpr fun p hi hj => hij (Subtype.ext (Set.ext fun x => ?_))
  rw [← q.mem_quotientClass i, ← q.mem_quotientClass j]
  have he : projectClass q i.property.2.choose = projectClass q j.property.2.choose :=
    Eq.trans (Eq.symm hi) hj
  simp only [quotientClass, mem_ofPred_eq, he]

theorem cut_mem {ζ : q.globalKernel.Character} {U : Set (Q.Points W)} (hu : IsClopen U)
    (f : finiteHecke ζ W) : (q.projectPoint ⁻¹' U).indicator f.val ∈ finiteHecke ζ W := by
  obtain ⟨ef,lf,C,hC,cf⟩ := f.property
  have h := hu.preimage (q.continuous_projectPoint (W := W))
  have hs : Function.support ((q.projectPoint ⁻¹' U).indicator f.val) ⊆
      Function.support f.val := by
    intro p hp
    by_cases hx : p ∈ q.projectPoint ⁻¹' U
    · exact fun hf => hp ((indicator_of_mem hx f.val).trans hf)
    · exact (hp (indicator_of_notMem hx _)).elim
  refine ⟨?_,?_,C,hC,fun p hp => cf p (closure_mono hs hp)⟩
  · intro j x z
    have he : q.projectPoint (W := W) ⟨j,q.globalKernel.embedAt W j z * x⟩ =
        q.projectPoint (W := W) ⟨j,x⟩ := by
      simp only [projectPoint, map_mul, pointsAt_embedAt, one_mul]
    simp only [Set.indicator, mem_preimage, he, ef]
    split <;> simp
  · rw [IsLocallyConstant.iff_eventually_eq] at lf ⊢
    intro p
    by_cases hp : p ∈ q.projectPoint ⁻¹' U
    · filter_upwards [h.isOpen.mem_nhds hp, lf p] with y hy ey
      rw [indicator_of_mem hy, indicator_of_mem hp, ey]
    · filter_upwards [h.isClosed.isOpen_compl.mem_nhds hp] with y hy
      rw [indicator_of_notMem hy, indicator_of_notMem hp]

theorem independent_bounded {ζ : q.globalKernel.Character}
    (hw : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ W)
    {T : Submodule ℂ (G.Points W → ℂ)} (ht : finiteHecke ζ W ≤ T)
    (L : ↥(q.globalKernel.BoundedClasses W) → T →ₗ[ℂ] ℂ)
    (D : ∀ i, OrbitalEvaluation q.projectPoint (q.quotientClass i)
      ((L i).comp (Submodule.inclusion ht)))
    (hn : ∀ i, (L i).comp (Submodule.inclusion ht) ≠ 0) : LinearIndependent ℂ L := by
  let := Q.points_zeroDimensional hw
  let R : (T →ₗ[ℂ] ℂ) →ₗ[ℂ] (finiteHecke ζ W →ₗ[ℂ] ℂ) :=
    { toFun := fun l => l.comp (Submodule.inclusion ht)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp R (OrbitalEvaluation.independent D q.quotientClass_measurable
    q.quotientClass_disjoint hn (fun _ h => q.cut_mem h))

end GlobalCentralExtension
end Langlands.Stabilization.Geometric
