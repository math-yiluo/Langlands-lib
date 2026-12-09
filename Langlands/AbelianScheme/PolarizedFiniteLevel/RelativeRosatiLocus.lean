import Langlands.AbelianScheme.PolarizedFiniteLevel.PullbackCoherence
import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AlgebraicGeometry.Picard.DualMapFiniteEqualityLocus
import Langlands.AbelianScheme.LieOrderBaseChange
import Mathlib.CategoryTheory.Linear.Basic

/-! # The relative Rosati locus of an actual order action -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable {S : Scheme.{u}} {B : AbelianScheme S}
    (P : Prerequisites.{u}) (W : DualWitness B) (lamB : B ⟶ W.dual P)
    {O : Type v} [Ring O] {I : Type w} [Finite I]
    (basis : Module.Basis I ℤ O) (star : O →+ O) (a : O →+* CategoryTheory.End B)

/-- The closed subscheme obtained by imposing the Rosati equations on the basis of the order. -/
def relativeRosatiLocus : Over S :=
  DualMapEquality.finiteLocus B W.hasDual
    (fun k => (groupHom ((a (star (basis k))).asHom ≫ lamB)).hom.hom)
    (fun k => (groupHom (lamB ≫ W.map P W (a (basis k)).asHom)).hom.hom)

instance relativeRosatiLocus_isClosedImmersion :
    IsClosedImmersion (relativeRosatiLocus P W lamB basis star a).hom := by
  unfold relativeRosatiLocus
  infer_instance

private theorem rosati_pullback_equation_iff (T : Over S) (f g : B ⟶ B) :
    (baseChange T.hom).map (f ≫ lamB) = (baseChange T.hom).map (lamB ≫ W.map P W g) ↔
      (baseChange T.hom).map f ≫ W.pullbackMap P T.hom (W.pullback P T.hom) lamB =
        W.pullbackMap P T.hom (W.pullback P T.hom) lamB ≫
          (W.pullback P T.hom).map P (W.pullback P T.hom) ((baseChange T.hom).map g) := by
  let β := W.baseChangeIso P T.hom (W.pullback P T.hom)
  rw [← cancel_mono β.hom]
  simp only [DualWitness.pullbackMap, Functor.map_comp, Category.assoc]
  rw [W.baseChangeIso_naturality P W T.hom (W.pullback P T.hom) (W.pullback P T.hom) g]

/-- Factorization on any scheme test is equivalent to the Rosati equations on the entire
order, for the pulled-back dual map and action. -/
theorem relativeRosatiLocus_nonempty_iff (T : Over S) :
    Nonempty (T ⟶ relativeRosatiLocus P W lamB basis star a) ↔
      ∀ x : O,
        (baseChangeOrderAction T.hom B a (star x)).asHom ≫
            W.pullbackMap P T.hom (W.pullback P T.hom) lamB =
          W.pullbackMap P T.hom (W.pullback P T.hom) lamB ≫
            (W.pullback P T.hom).map P (W.pullback P T.hom)
              (baseChangeOrderAction T.hom B a x).asHom := by
  let BT := (baseChange T.hom).obj B
  let WT := W.pullback P T.hom
  let lamT := W.pullbackMap P T.hom WT lamB
  let aT := baseChangeOrderAction T.hom B a
  let φ : O →+ (BT ⟶ BT) :=
    (CategoryTheory.End.addEquiv (X := BT)).toAddMonoidHom.comp aT.toAddMonoidHom
  let L : O →ₗ[ℤ] (BT ⟶ WT.dual P) :=
    (Linear.rightComp ℤ BT lamT).comp (φ.comp star).toIntLinearMap
  let R : O →ₗ[ℤ] (BT ⟶ WT.dual P) :=
    (Linear.leftComp ℤ (WT.dual P) lamT).comp ((WT.mapAddHom P WT).comp φ).toIntLinearMap
  have hBasis : (∀ k, L (basis k) = R (basis k)) ↔ ∀ x, L x = R x :=
    ⟨fun h x => DFunLike.congr_fun (basis.ext h) x, fun h k => h (basis k)⟩
  rw [relativeRosatiLocus, DualMapEquality.finiteLocus_nonempty_iff]
  refine Iff.trans ?_ hBasis
  apply forall_congr'
  intro k
  apply Iff.trans ?_ (rosati_pullback_equation_iff P W lamB T _ _)
  constructor
  · intro h
    apply Additive.toMul.injective
    apply Grp.hom_ext
    exact h
  · intro h
    exact congrArg (fun f => (groupHom f).hom.hom) h

#print axioms relativeRosatiLocus_isClosedImmersion
#print axioms rosati_pullback_equation_iff
#print axioms relativeRosatiLocus_nonempty_iff

end Langlands.AbelianScheme.PolarizedFiniteLevel
