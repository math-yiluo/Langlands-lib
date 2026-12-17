import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Ngo.Counting.TorsorDescent
import WeilConjectures.AlgebraicGeometry.ClosedPointResidueField
import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of geometric sections and their twists -/

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology Langlands.ProfiniteCohomology

universe u

namespace TorsorDescent

variable {k : Type u} [Field k]

/-- Factor a geometric point through the image of its residue field. -/
private theorem finitePoint {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom]
    (p : ringTest k (AlgebraicClosure k) ⟶ Y) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k E)
      (q : ringTest k E ⟶ Y), ringTestMap k E.val ≫ q = p := by
  obtain ⟨⟨s, φ⟩, hφ⟩ :=
    (Scheme.SpecToEquivOfField (AlgebraicClosure k) Y.left).symm.surjective p.left
  change Spec.map φ ≫ Y.left.fromSpecResidueField s = p.left at hφ
  let := (Y.hom.residueFieldAlgebraMap s).toAlgebra
  let r : ringTest k (Y.left.residueField s) ⟶ Y :=
    Over.homMk (Y.left.fromSpecResidueField s) (Y.hom.specMap_residueFieldAlgebraMap s).symm
  have hbase : CommRingCat.ofHom (Y.hom.residueFieldAlgebraMap s) ≫ φ =
      CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)) := by
    rw [← Spec.map_inj, Spec.map_comp, Y.hom.specMap_residueFieldAlgebraMap,
      ← Category.assoc, hφ]
    exact Over.w p
  let i : Y.left.residueField s →ₐ[k] AlgebraicClosure k :=
    { φ.hom with commutes' := fun a => congrArg (fun f => f.hom a) hbase }
  have : Algebra.IsAlgebraic k (Y.left.residueField s) :=
    Algebra.IsAlgebraic.of_injective i i.injective
  have : Module.Finite k (Y.left.residueField s) :=
    (Y.hom.isClosed_singleton_iff_finite_residueField s).mp
      ((Y.hom.isClosed_singleton_iff_isAlgebraic_residueField s).mpr inferInstance)
  refine ⟨i.fieldRange, Module.Finite.equiv i.equivFieldRange.toLinearEquiv,
    ringTestMap k i.equivFieldRange.toAlgHom ≫ r, ?_⟩
  rw [← Category.assoc, ← ringTestMap_comp]
  exact Over.OverMorphism.ext hφ

variable (k) (G : CommGroupScheme (Spec (CommRingCat.of k)))
  {X : Over (Spec (CommRingCat.of k))} [a : SchemeAction G.toGrp X]
  (A : QuotientObject G.toGrp X)

/-- Choose a section on an fppf cover member together with a geometric point of it. -/
private theorem coverPoint :
    ∃ Z : Over (Spec (CommRingCat.of k)), LocallyOfFiniteType Z.hom ∧
      Nonempty (A.P.F.obj (op Z)) ∧ Nonempty (ringTest k (AlgebraicClosure k) ⟶ Z) := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  obtain ⟨t⟩ : Nonempty T.left := inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  obtain ⟨Z, g, hZ, -, hfp, z, -⟩ := Scheme.exists_flat_mem_of_mem_fppfTopology_over
    (A.P.locallyNonempty T) t
  have hg : g.left = Z.hom := by simpa [T] using Over.w g
  have hft : LocallyOfFiniteType Z.hom := hg ▸ (inferInstance : LocallyOfFiniteType g.left)
  refine ⟨Z, hft, hZ, ?_⟩
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  obtain ⟨s, -, hs⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isClosed_univ.isLocallyClosed
  let := (Z.hom.residueFieldAlgebraMap s).toAlgebra
  have : Module.Finite k (Z.left.residueField s) := Z.hom.finite_residueField_of_isClosed s hs
  let i : Z.left.residueField s →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  exact ⟨ringTestMap k i ≫ Over.homMk (Z.left.fromSpecResidueField s)
    (Z.hom.specMap_residueFieldAlgebraMap s).symm⟩

private theorem pull_comp {U V W : Over (Spec (CommRingCat.of k))} (f : U ⟶ V) (g : V ⟶ W)
    (w : A.P.F.obj (op W)) :
    A.P.F.map f.op (A.P.F.map g.op w) = A.P.F.map (f ≫ g).op w := by
  rw [op_comp, A.P.F.map_comp, ConcreteCategory.comp_apply]

/-- Descend the cover point and the translating element simultaneously. -/
private theorem finiteSection [LocallyOfFiniteType G.X.hom]
    {Z : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Z.hom]
    (y : A.P.F.obj (op Z)) (p : ringTest k (AlgebraicClosure k) ⟶ Z) (x : GeoSection k G A) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k E)
      (w : A.P.F.obj (op (ringTest k E))), A.P.F.map (ringTestMap k E.val).op w = x := by
  let d := A.P.action.diff (A.P.F.map p.op y) x
  have : LocallyOfFiniteType (G.X ⊗ Z).hom := by rw [Over.tensorObj_hom]; infer_instance
  obtain ⟨E, hE, q, hq⟩ := finitePoint (lift d p)
  let u := A.P.action.act (fst G.X Z) (A.P.F.map (snd G.X Z).op y)
  refine ⟨E, hE, A.P.F.map q.op u, ?_⟩
  rw [pull_comp, hq]
  unfold u
  rw [A.P.action.naturality, lift_fst]
  rw [pull_comp, lift_snd]
  exact A.P.action.diff_act _ _

/-- The translate of a section defined over `E` depends only on the restriction to `E`. -/
private theorem twist_locallyConstant {E : IntermediateField k (AlgebraicClosure k)}
    [FiniteDimensional k E] (y : A.P.F.obj (op (ringTest k E))) :
    IsLocallyConstant (sectionTwist k G A (A.P.F.map (ringTestMap k E.val).op y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous fun h : Gal(AlgebraicClosure k/k) => g⁻¹ * h :=
    continuous_const.mul continuous_id
  have hn : ∀ᶠ h in nhds g, g⁻¹ * h ∈ E.fixingSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]
      exact E.fixingSubgroup_isOpen.mem_nhds (one_mem _))
  filter_upwards [hn] with h hh
  have he : h.toAlgHom.comp E.val = g.toAlgHom.comp E.val := by
    ext b
    have e := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh b.val b.property
    change g.symm (h b.val) = b.val at e
    exact g.symm_apply_eq.mp e
  unfold sectionTwist
  rw [pull_comp, pull_comp, ← ringTestMap_comp, ← ringTestMap_comp, he]

/-- Compose the translations taking `g(h(x))` back to `g(x)` and then to `x`. -/
private theorem twist_mul (x : GeoSection k G A) (g h : Gal(AlgebraicClosure k/k)) :
    sectionTwist k G A x (g * h) = sectionTwist k G A x g * g • sectionTwist k G A x h := by
  let t := ringTestMap k g.toAlgHom
  let s := ringTestMap k h.toAlgHom
  have e : ringTestMap k (g * h).toAlgHom = t ≫ s :=
    ringTestMap_comp k h.toAlgHom g.toAlgHom
  change A.P.action.diff (A.P.F.map (ringTestMap k (g * h).toAlgHom).op x) x =
    A.P.action.diff (A.P.F.map t.op x) x * (t ≫ A.P.action.diff (A.P.F.map s.op x) x)
  rw [e, ← pull_comp, ← A.P.action.diff_naturality t (A.P.F.map s.op x) x]
  symm
  apply A.P.action.eq_diff
  rw [A.P.action.mul_act, A.P.action.diff_act, A.P.action.diff_act]

private theorem twist_fixed (x : GeoSection k G A) (g : Gal(AlgebraicClosure k/k)) :
    letI := geometricAction k G a
    sectionTwist k G A x g • RingPoint.coefficientEquiv X g (sectionPoint k G A x) =
      sectionPoint k G A x := by
  let t := ringTestMap k g.toAlgHom
  have e : RingPoint.coefficientEquiv X g (sectionPoint k G A x) =
      (A.a.app _ (A.P.F.map t.op x)).down := by
    exact congrArg ULift.down (NatTrans.naturality_apply A.a t.op x).symm
  rw [e]
  exact (A.equivariant (sectionTwist k G A x g) (A.P.F.map t.op x)).symm.trans
    (congrArg (fun w => (A.a.app _ w).down) (A.P.action.diff_act _ _))

/-- Package a locally constant twist as a continuous one-cocycle. -/
private theorem twist_cocycle [IsSmoothRep (pointModule k G)] (x : GeoSection k G A)
    (h : IsLocallyConstant (sectionTwist k G A x)) :
    ∃! z : pointCocycles k G, ∀ g, cocycleValue k G z g = sectionTwist k G A x g := by
  let f : Gal(AlgebraicClosure k/k) → pointModule k G :=
    fun g => Additive.ofMul (sectionTwist k G A x g)
  have hm (g t) : f (g * t) = f g + (pointModule k G).ρ g (f t) :=
    congrArg Additive.ofMul (twist_mul k G A x g t)
  obtain ⟨z, hz⟩ := exists_cocycles_one_of_crossedHom (pointModule k G) f
    (h.comp Additive.ofMul) hm
  refine ⟨z, fun g => congrArg Additive.toMul (hz g), ?_⟩
  intro w hw
  apply cocycleFun_injective (pointModule k G)
  funext v
  rw [eq_const_of_fin_one v]
  exact (congrArg Additive.ofMul (hw (v 0))).trans (hz (v 0)).symm

end TorsorDescent

open TorsorDescent

/-- Geometric sections of an fppf quotient object descend to finite extensions
and define unique continuous cocycles fixing their images under the twisted action. -/
theorem torsorDescent : TorsorDescentStatement.{u} := by
  intro k _ _ G _ _ X a A
  obtain ⟨Z, hZ, ⟨y⟩, ⟨p⟩⟩ := coverPoint k G A
  refine ⟨⟨A.P.F.map p.op y⟩, fun x => ?_⟩
  obtain ⟨E, hE, w, hw⟩ := finiteSection k G A y p x
  refine ⟨⟨E, hE, w, hw⟩, twist_cocycle k G A x ?_, twist_fixed k G A x⟩
  rw [← hw]
  exact twist_locallyConstant k G A w

end Langlands.Ngo.Counting
