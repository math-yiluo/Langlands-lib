import Langlands.Endoscopy.Weighted.FacetTameDescentModel
import Langlands.BruhatTits.IntegralModels.FiniteReductiveQuotient
import Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof

/-! # Frobenius forms of geometric cyclic gradings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance frobeniusAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- The Lie map of a geometric isomorphism applied to the extension of
scalars of a rational Lie vector. -/
def formLie {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (ψ : (extG G) ≅ extG H) (X : RationalLie.Space G) :
    Additive (lieKernel (extG H) kbar) :=
  Lie.targetMapLinear ψ.hom kbar ((Lie.kernelBaseChangeLinearEquiv k kbar G kbar).symm
    (GeometricLie.extend kbar G X).val)

omit [Finite k] in
theorem rational_smul_zero {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (g : rationalPoints G) : g • (0 : RationalLie.Space G) = 0 :=
  map_zero (adjoint G k (AffineWeil.sectionsCoeffEquiv k G g))

omit [Finite k] in
theorem rational_smul_add {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (g : rationalPoints G) (X Y : RationalLie.Space G) : g • (X + Y) = g • X + g • Y :=
  map_add (adjoint G k (AffineWeil.sectionsCoeffEquiv k G g)) X Y

namespace GeometricGrading

/-- The twisted Frobenius `Y ↦ ϑ (Ad(g) (Frob Y))` on the geometric Lie algebra. -/
def twistLie (Γ : GeometricGrading t v w) (Y : Additive (lieKernel Γ.S.G kbar)) :
    Additive (lieKernel Γ.S.G kbar) :=
  Γ.S.autLie (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist)
    (adjoint Γ.S.G kbar Γ.conj (arithmeticFrobenius k • Y))

/-- A form of the split group over the residue field whose Frobenius is the
twisted Frobenius of the geometric grading. -/
structure Form (Γ : GeometricGrading t v w) where
  G : GroupScheme (Spec (CommRingCat.of k))
  [affine : IsAffineHom G.X.hom]
  reductive : IsConnectedReductive G
  rank : splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤
    (Module.finrank ℤ D.X : ℕ∞)
  ψ : (extG G) ≅ extG Γ.S.G
  frobenius (x : GeometricLie.Points kbar G) :
    Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
        ((Lie.affineBaseChangeEquiv k kbar G kbar).symm (arithmeticFrobenius k • x) ≫
          ψ.hom.hom.hom) =
      Γ.twistPoints (arithmeticFrobenius k • Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
        ((Lie.affineBaseChangeEquiv k kbar G kbar).symm x ≫ ψ.hom.hom.hom))
  lie (Y : Additive (lieKernel Γ.S.G kbar)) :
    Γ.twistLie Y = Y ↔ ∃ X : RationalLie.Space G,
      formLie ψ X = (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm Y

attribute [instance] Form.affine

variable {Γ : GeometricGrading t v w}

/-- An action of the `m`-th roots of unity on a Frobenius form, with its full
fixed group, descending the action through `θ` and its fixed group. -/
structure Form.Action (E : Γ.Form) where
  a : AutomorphicAction (FiniteOrderAction.rootsGroup k Γ.m) E.G
  C : GroupScheme (Spec (CommRingCat.of k))
  [smooth : Smooth C.X.hom]
  [affineC : IsAffineHom C.X.hom]
  j : C ⟶ E.G
  fixed : a.fixedSubgroup.IsRepresentedBy j
  closed : IsClosedSubgroup j
  ψC : (GroupScheme.baseChange (algebraBaseMap k kbar)).obj C ≅ Γ.C
  square : (GroupScheme.baseChange (algebraBaseMap k kbar)).map j ≫ E.ψ.hom = ψC.hom ≫ Γ.j
  grade (X : RationalLie.Space E.G) (n : ZMod Γ.m) :
    X ∈ GradedNilpotent.grade a n ↔ formLie E.ψ X ∈ GradedNilpotent.grade Γ.action n

attribute [instance] Form.Action.smooth Form.Action.affineC

/-- Common grades are fixed by the twisted Frobenius on the Lie algebra. -/
theorem twistLie_expand (Γ : GeometricGrading t v w) {d : ℚ} {z : Residues R k}
    (hz : z ∈ t.grade v d) : Γ.twistLie (Γ.S.expand z) = Γ.S.expand z := by
  unfold twistLie
  rw [Γ.frobeniusLie z, t.frobenius_eq_of_mem_grade v (τ := frobeniusOperator k) rfl hz]

/-- Coordinates whose expansion is fixed by the twisted Frobenius are fixed by
the Frobenius operator of the transport. -/
theorem frobenius_eq_of_twistLie (Γ : GeometricGrading t v w) {z : Residues R k}
    (hz : Γ.twistLie (Γ.S.expand z) = Γ.S.expand z) :
    t.frobenius (frobeniusOperator k) z = z := by
  apply Γ.S.expand.injective
  rw [← Γ.frobeniusLie z]
  exact hz

/-- The expansion of the common grade of depth `d` in the geometric Lie algebra. -/
def expandHom (Γ : GeometricGrading t v w) (d : ℚ) :
    t.grade v d →+ Additive (lieKernel (extG Γ.S.G) kbar) :=
  (((Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm.toLinearMap.toAddMonoidHom).comp
    Γ.S.expand.toLinearMap.toAddMonoidHom).comp (t.grade v d).subtype

namespace Form

variable (E : Γ.Form)

/-- The Lie map of a Frobenius form as an additive map. -/
def lieHom : RationalLie.Space E.G →+ Additive (lieKernel (extG Γ.S.G) kbar) :=
  ((Lie.targetMapLinear E.ψ.hom kbar).toAddMonoidHom.comp
    (Lie.kernelBaseChangeLinearEquiv k kbar E.G kbar).symm.toLinearMap.toAddMonoidHom).comp
      (lieKernelMapLinear E.G (Algebra.ofId k kbar)).toAddMonoidHom

theorem lieHom_apply (X : RationalLie.Space E.G) : E.lieHom X = formLie E.ψ X := rfl

theorem lieHom_injective : Function.Injective E.lieHom := by
  have := E.reductive.smooth
  have h₁ : Function.Injective (lieKernelMapLinear E.G (Algebra.ofId k kbar)) :=
    fun _ _ h => Lie.lieKernelMapLinear_base_injective k kbar E.G h
  have h₃ : Function.Injective (Lie.targetMapLinear E.ψ.hom kbar) := by
    have hinv : ∀ a, Lie.targetMapLinear E.ψ.inv kbar (Lie.targetMapLinear E.ψ.hom kbar a) = a := by
      intro a
      rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, Iso.hom_inv_id,
        Lie.targetMapLinear_id, LinearMap.id_apply]
    exact Function.LeftInverse.injective hinv
  exact h₃.comp ((LinearEquiv.injective _).comp h₁)

theorem lieHom_smul (c : k) (X : RationalLie.Space E.G) :
    E.lieHom (c • X) = algebraMap k kbar c • E.lieHom X := by
  change Lie.targetMapLinear E.ψ.hom kbar ((Lie.kernelBaseChangeLinearEquiv k kbar E.G kbar).symm
    (lieKernelMapLinear E.G (Algebra.ofId k kbar) (c • X))) = _
  rw [LinearMap.map_smulₛₗ, LinearEquiv.map_smul, LinearMap.map_smul]
  rfl

theorem expandHom_mem (d : ℚ) (X : t.grade v d) : Γ.expandHom d X ∈ E.lieHom.range := by
  obtain ⟨Y, hY⟩ := (E.lie _).mp (Γ.twistLie_expand X.property)
  exact ⟨Y, hY⟩

/-- The Lie identification of the common grade of depth `d` with rational Lie
vectors of the form. -/
def gradeLie (d : ℚ) : t.grade v d →+ RationalLie.Space E.G :=
  ((AddMonoidHom.ofInjective E.lieHom_injective).symm.toAddMonoidHom).comp
    ((Γ.expandHom d).codRestrict E.lieHom.range (E.expandHom_mem d))

theorem lieHom_gradeLie (d : ℚ) (X : t.grade v d) :
    E.lieHom (E.gradeLie d X) =
      (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand X.val) :=
  AddMonoidHom.apply_ofInjective_symm E.lieHom_injective _

theorem gradeLie_injective (d : ℚ) : Function.Injective (E.gradeLie d) := by
  intro X Y h
  have e := congrArg E.lieHom h
  rw [lieHom_gradeLie, lieHom_gradeLie] at e
  exact Subtype.ext (Γ.S.expand.injective ((LinearEquiv.injective _) e))

theorem gradeLie_smul (d : ℚ) (c : k) (X : t.grade v d) :
    E.gradeLie d ⟨c • X.val, t.smul_mem_grade v d c X⟩ = c • E.gradeLie d X := by
  apply E.lieHom_injective
  rw [lieHom_gradeLie, lieHom_smul, lieHom_gradeLie]
  change (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand (c • X.val)) = _
  rw [← algebraMap_smul kbar c X.val, LinearEquiv.map_smul, LinearEquiv.map_smul]

namespace Action

variable {E} (A : E.Action)

theorem isFixed (g : rationalPoints A.C) : A.a.IsFixed (rationalPoints.map A.j g) := by
  have hm : g ≫ A.j.hom.hom ∈ A.a.fixedSubgroup.carrier _ := by
    rw [← A.fixed.2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  rw [rationalPoints.map_apply]
  exact hm

theorem gradeLie_mem {d : ℚ} {n : ℤ} (h : d * Γ.m = n) (X : t.grade v d) :
    E.gradeLie d X ∈ GradedNilpotent.grade A.a (n : ZMod Γ.m) := by
  refine (A.grade _ _).mpr ?_
  rw [← lieHom_apply, lieHom_gradeLie]
  exact Γ.expand_mem_grade h X.property

/-- When Frobenius-fixed inertia-fixed coordinates lie in the common grades,
the Lie identification maps the common grade onto the graded piece. -/
theorem range_gradeLie
    (hfix : ∀ (d : ℚ) (z : Residues R k), z ∈ t.geometricGrade v d →
      t.frobenius (frobeniusOperator k) z = z → z ∈ t.grade v d)
    {d : ℚ} {n : ℤ} (h : d * Γ.m = n) :
    (E.gradeLie d).range = (GradedNilpotent.grade A.a (n : ZMod Γ.m)).toAddSubgroup := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact A.gradeLie_mem h X
  · intro Y hY
    have hι : E.lieHom Y ∈ GradedNilpotent.grade Γ.action (n : ZMod Γ.m) := (A.grade Y _).mp hY
    set z := Γ.S.expand.symm (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar (E.lieHom Y))
      with hz
    have hzY : (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand z) =
        E.lieHom Y := by
      rw [hz, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    have hgeo : z ∈ t.geometricGrade v d := (Γ.grade d n h z).mp (hzY ▸ hι)
    have htw : Γ.twistLie (Γ.S.expand z) = Γ.S.expand z := (E.lie _).mpr ⟨Y, hzY.symm⟩
    have hzt : z ∈ t.grade v d := hfix d z hgeo (Γ.frobenius_eq_of_twistLie htw)
    refine ⟨⟨z, hzt⟩, E.lieHom_injective ?_⟩
    rw [lieHom_gradeLie]
    exact hzY

/-- The rational points of the fixed group preserve the image of each common grade. -/
theorem smul_mem_range
    (hfix : ∀ (d : ℚ) (z : Residues R k), z ∈ t.geometricGrade v d →
      t.frobenius (frobeniusOperator k) z = z → z ∈ t.grade v d)
    (d : ℚ) (g : rationalPoints A.C) (X : t.grade v d) :
    rationalPoints.map A.j g • E.gradeLie d X ∈ (E.gradeLie d).range := by
  by_cases hX : X = 0
  · subst hX
    rw [map_zero, rational_smul_zero]
    exact zero_mem _
  · obtain ⟨n, hn⟩ := Γ.support d X.val (t.grade_le_geometricGrade v d X.property)
      (fun h => hX (Subtype.ext h))
    rw [A.range_gradeLie hfix hn]
    exact smul_mem_lieWeightSpace_of_isFixed A.a (A.isFixed g) _ _ (A.gradeLie_mem hn X)

variable {d : ℚ}
  (hs : ∀ (g : rationalPoints A.C) (X : t.grade v d),
    rationalPoints.map A.j g • E.gradeLie d X ∈ (E.gradeLie d).range)

/-- The action of a rational point of the fixed group on a common grade. -/
def gsmul (g : rationalPoints A.C) (X : t.grade v d) : t.grade v d :=
  (AddMonoidHom.ofInjective (E.gradeLie_injective d)).symm ⟨_, hs g X⟩

theorem gradeLie_gsmul (g : rationalPoints A.C) (X : t.grade v d) :
    E.gradeLie d (A.gsmul hs g X) = rationalPoints.map A.j g • E.gradeLie d X :=
  AddMonoidHom.apply_ofInjective_symm (E.gradeLie_injective d) _

/-- The additive action of the rational points of the fixed group on a common grade. -/
@[instance_reducible]
def gradeAction : DistribMulAction (rationalPoints A.C) (t.grade v d) where
  smul := A.gsmul hs
  one_smul X := E.gradeLie_injective d (by
    change E.gradeLie d (A.gsmul hs 1 X) = _
    rw [A.gradeLie_gsmul, map_one, one_smul])
  mul_smul g h X := E.gradeLie_injective d (by
    change E.gradeLie d (A.gsmul hs (g * h) X) = E.gradeLie d (A.gsmul hs g (A.gsmul hs h X))
    rw [A.gradeLie_gsmul, A.gradeLie_gsmul, A.gradeLie_gsmul, map_mul, mul_smul])
  smul_zero g := E.gradeLie_injective d (by
    change E.gradeLie d (A.gsmul hs g 0) = _
    rw [A.gradeLie_gsmul, map_zero, rational_smul_zero])
  smul_add g X Y := E.gradeLie_injective d (by
    change E.gradeLie d (A.gsmul hs g (X + Y)) = E.gradeLie d (A.gsmul hs g X + A.gsmul hs g Y)
    rw [A.gradeLie_gsmul, map_add, map_add, A.gradeLie_gsmul, A.gradeLie_gsmul,
      rational_smul_add])

end Action
end Form
end GeometricGrading

namespace GeometricGrading.Form.Action

variable {Γ : GeometricGrading t v w} {E : Γ.Form} (A : E.Action)
  (hs : ∀ (d : ℚ) (g : rationalPoints A.C) (X : t.grade v d),
    rationalPoints.map A.j g • E.gradeLie d X ∈ (E.gradeLie d).range)

/-- The finite group of rational points of the fixed group, acting on every
common grade. -/
def residual : Residual t v where
  H := rationalPoints A.C
  finite := Langlands.GroupScheme.finite_rationalPoints A.C
  action d := A.gradeAction (hs d)

variable (hr : ∀ (d : ℚ) (n : ℤ), d * Γ.m = n →
    (E.gradeLie d).range = (GradedNilpotent.grade A.a (n : ZMod Γ.m)).toAddSubgroup)

/-- The residual grading given by a Frobenius form with a descended action. -/
def grading : (A.residual hs).Grading where
  G := E.G
  reductive := E.reductive
  rank := E.rank
  m := Γ.m
  unit := Γ.unit
  a := A.a
  C := A.C
  j := A.j
  fixed := A.fixed
  closed := A.closed
  groupEquiv := MulEquiv.refl _
  lie := E.gradeLie
  injective := E.gradeLie_injective
  linear := E.gradeLie_smul
  image := hr
  support d X hX := Γ.support d X.val (t.grade_le_geometricGrade v d X.property)
    (fun h => hX (Subtype.ext h))
  equivariant d g X := A.gradeLie_gsmul (hs d) g X

/-- The residual grading of a Frobenius form descends the geometric grading. -/
theorem descends : (A.grading hs hr).Descends Γ :=
  ⟨E.ψ, A.ψC, rfl, fun d X => E.lieHom_gradeLie d X, A.square, E.frobenius⟩

end GeometricGrading.Form.Action

/-- Every geometric cyclic grading has a Frobenius form over the residue field. -/
def FrobeniusFormStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} (Γ : GeometricGrading t v w),
    Nonempty Γ.Form

/-- On every Frobenius form of a geometric cyclic grading, the action of the
roots of unity through `θ` and its full fixed group descend. -/
def FrobeniusActionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} (Γ : GeometricGrading t v w)
    (E : Γ.Form), Nonempty E.Action

/-- For a transport realized by a chart at a position, coordinates satisfying
the descent equations of the inertia and fixed by the Frobenius operator lie in
the common grade. -/
def FrobeniusGradeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ},
    C.Realizes t → t.Position v → ∀ (d : ℚ) (z : Residues R k),
      z ∈ t.geometricGrade v d → t.frobenius (frobeniusOperator k) z = z → z ∈ t.grade v d

/-- The Frobenius descent of geometric cyclic gradings follows from the
existence of Frobenius forms, the descent of the action to them, and the
Frobenius description of the common grades. -/
theorem geometricDescent_of_frobenius (hF : FrobeniusFormStatement.{i,x,y,r})
    (hA : FrobeniusActionStatement.{i,x,y,r}) (hG : FrobeniusGradeStatement.{i,x,y,r,u}) :
    GeometricDescentStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N _ _ _ htC hv _ Γ
  obtain ⟨E⟩ := hF Γ
  obtain ⟨act⟩ := hA Γ E
  have hfix := hG htC hv
  exact ⟨_, act.grading (act.smul_mem_range hfix) (fun d n h => act.range_gradeLie hfix h),
    act.descends (act.smul_mem_range hfix) (fun d n h => act.range_gradeLie hfix h)⟩
end Langlands.Endoscopy.Weighted.Facet
