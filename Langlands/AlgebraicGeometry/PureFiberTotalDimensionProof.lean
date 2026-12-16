import Langlands.AlgebraicGeometry.PureFiberTotalDimension
import Langlands.AlgebraicGeometry.SchemeLocalFiberDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.F6Rank128.FiberResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreBaseIso

/-! # The total dimension of a family with nonempty pure-dimensional fibres -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.SchemeFiberGeometry

/-- Apply additivity of transcendence degree to the residue field tower. -/
theorem pointClosureFiberDimension : PointClosureFiberDimensionStatement.{u} := by
  intro k _ X S p f hp hf x
  let : Algebra k (S.residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ S.Γevaluation (f x)).hom.toAlgebra
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra (S.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (S.residueField (f x)) (X.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq'
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫ X.Γevaluation x =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ S.Γevaluation (f x)) ≫ f.residueFieldMap x := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.Γevaluation_naturality f x]
      rfl
    exact congrArg CommRingCat.Hom.hom h
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    change LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k X (f ≫ p),
    topologicalKrullDim_closure_singleton_eq_trdeg k S p,
    topologicalKrullDim_closure_singleton_eq_trdeg (S.residueField (f x)) _
      (f.fiberToSpecResidueField (f x)), f.trdeg_residueField_fiber x,
    ← trdeg_add_eq k (S.residueField (f x)), map_add, WithBot.coe_add]

/-- The pointwise upper bound holds on all components. A generic point of a
fibre component over a generic point of a maximal-dimensional base component
realizes equality. -/
theorem pureFiberTotalDimension : PureFiberTotalDimensionStatement.{u} := by
  intro k _ X S p f d hp hpc hf _ hs hdim
  have hpoint := pointClosureFiberDimension k X S p f hp hf
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_irreducibleComponents (X := X)]
    refine iSup_le fun Z => ?_
    let x := (genericPoints.ofComponent Z).1
    have hx : closure ({x} : Set X) = Z.1 := genericPoints.isGenericPoint_ofComponent Z
    rw [← hx, hpoint]
    refine add_le_add (topologicalKrullDim_subspace_le S _) ?_
    refine (topologicalKrullDim_subspace_le (f.fiber (f x)) _).trans ?_
    rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
    exact iSup_le fun W => (hdim _ W.1 W.2).le
  · cases isEmpty_or_nonempty S with
    | inl hempty =>
      rw [(topologicalKrullDim_eq_bot_iff_isEmpty S).mpr hempty, WithBot.bot_add]
      exact bot_le
    | inr hne =>
      have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
      have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
      have : _root_.AlgebraicGeometry.IsNoetherian S := {}
      obtain ⟨Z, hZ, hmax⟩ := Set.exists_max_image (irreducibleComponents S)
        (fun W => topologicalKrullDim W) NoetherianSpace.finite_irreducibleComponents
        ⟨_, irreducibleComponent_mem_irreducibleComponents hne.some⟩
      let s := (genericPoints.ofComponent ⟨Z, hZ⟩).1
      have hz : closure ({s} : Set S) = Z := genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩
      have hbase : topologicalKrullDim S ≤ topologicalKrullDim (closure ({s} : Set S)) := by
        rw [hz, topologicalKrullDim_eq_iSup_irreducibleComponents (X := S)]
        exact iSup_le fun W => hmax W.1 W.2
      obtain ⟨t, ht⟩ := f.surjective s
      have y : Nonempty (f.fiber s) := by
        rw [← ht]
        exact ⟨f.asFiber t⟩
      let W : irreducibleComponents (f.fiber s) :=
        ⟨_, irreducibleComponent_mem_irreducibleComponents y.some⟩
      let z := genericPoints.ofComponent W
      let x := f.fiberι s z.1
      have hxs : f x = s := (f.fiberHomeo s z.1).2
      have hx := mem_genericPoints_asFiber_fiberι f s z.1 z.2
      have hdimx := hdim (f x) (closure ({f.asFiber x} : Set (f.fiber (f x)))) hx
      refine le_trans ?_ (topologicalKrullDim_subspace_le X (closure ({x} : Set X)))
      rw [hpoint, hdimx, hxs]
      exact add_le_add_left hbase _

/-- Both versions of the dimension formula. -/
theorem pureFiberDimensionFormula : PureFiberDimensionFormulaStatement.{u} :=
  ⟨pointClosureFiberDimension, pureFiberTotalDimension⟩

end Langlands.AlgebraicGeometry.SchemeFiberGeometry
