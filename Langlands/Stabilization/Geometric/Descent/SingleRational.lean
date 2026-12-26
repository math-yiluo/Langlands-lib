import Langlands.Stabilization.Geometric.Descent.NoncentralRational
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof
import Langlands.Stabilization.Geometric.Descent.IdentityDescent

/-! # Rational descent with a single unipotent coefficient per class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    {S : Finset (Place F)} {K : ∀ i, Levels (G.component i).G}

section General

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (Z : InvariantSum.{u,v,w,r} A e K)

/-- At nonzero weight take the one chosen unipotent coordinate in the Jordan slice. -/
def InvariantSum.singleInner (d : RationalFibre q (A.semisimple e)) : ℂ :=
  if h : Z.weight d ≠ 0 then
    let B := Z.term d h
    B.C.aEndEll B.coordinate.val
  else 0

theorem InvariantSum.endoscopicInner_eq_singleInner
    (hsc : Q.toMultipleGroup.SimplyConnectedDerived) : Z.endoscopicInner = Z.singleInner := by
  funext d
  unfold endoscopicInner singleInner
  split_ifs with h
  · let B := Z.term d h
    apply B.endoscopicValue_of_connected _ B.coordinate B.jordan
    have hs := B.semisimple.map (D := Q.component (q.index B.i)) (q.map B.i)
    exact ((semisimpleCentralizer F _ (Q.component (q.index B.i)).reductive B.image
      (((Q.component (q.index B.i)).semisimple_iff _).mp hs)).2 (hsc _)).connectedSpace
  · rfl

theorem InvariantSum.endoscopicDescent_iff_of_empty (C : CoefficientFamilies.{u,v,w,r} A)
    [IsEmpty (RationalFibre q (A.semisimple e))] : Z.EndoscopicDescent C ↔ C.aEndEll e = 0 := by
  have h : ∀ d, Z.endoscopicInner d = 0 := fun d => isEmptyElim d
  simp [EndoscopicDescent, endoscopicValue, rationalDescentSum, h]

end General

namespace TrivialQuotient

variable {χ : (globalExtension G).globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.Γ} {C : CoefficientFamilies.{u,v,w,r} A}
    (Z : InvariantSum.{u,v,w,r} (q := globalExtension G) A e K)

theorem levels_eq : Z.levels = K := by
  funext i
  exact (Z.projects i).trans (levels (K i))

/-- Formula (1.8) with the original levels and one unipotent coefficient per class. -/
def SingleDescent (C : CoefficientFamilies.{u,v,w,r} A) : Prop :=
  (Function.support fun d => fibreWeight (globalExtension G) (A.semisimple e) K Z.rep d *
    Z.singleInner d).Finite ∧
  C.aEndEll e = rationalDescentSum (globalExtension G) (A.semisimple e) K Z.rep Z.singleInner

theorem singleDescent_iff (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    SingleDescent Z C ↔ Z.EndoscopicDescent C := by
  unfold SingleDescent InvariantSum.EndoscopicDescent InvariantSum.endoscopicValue InvariantSum.weight
  rw [Z.endoscopicInner_eq_singleInner hsc, levels_eq Z]

variable (Y : MeasuredSystem (q := globalExtension G) X C e rationalComponentRatio unipotentBounded)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))
    (hdim : DescendantDimensionStatement.{u}) (ha : A.admissibleΓ e)
    (hn : ¬ CentralΓ (globalExtension G) A e)

include hsc ih hdim ha hn in
theorem noncentral_single_iff : SingleDescent Y.sum C ↔ C.aEndEll e = C.aEll e :=
  (singleDescent_iff Y.sum hsc).trans (Y.noncentral_iff ih hdim ha hn)

include hsc ih hdim ha hn in
theorem noncentral_single_of_quasiSplit (hg : G.toMultipleGroup.IsQuasiSplit) :
    SingleDescent Y.sum C :=
  (singleDescent_iff Y.sum hsc).mpr (Y.noncentral_of_quasiSplit ih hdim ha hn hg)

end TrivialQuotient

end Langlands.Stabilization.Geometric.Descent
