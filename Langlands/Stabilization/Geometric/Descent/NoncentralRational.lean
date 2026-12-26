import Langlands.Stabilization.Geometric.Descent.CentralLocalization
import Langlands.Stabilization.Geometric.Descent.DescendantDimension
import Langlands.Stabilization.Geometric.Descent.EndoscopicInduction
import Langlands.Stabilization.Geometric.Descent.InvariantDescentProof
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.UnipotentOutsideProof
import Langlands.Stabilization.Geometric.UnipotentClassProof
import Langlands.Stabilization.Geometric.UnipotentCentralProjectionProof
import Langlands.Stabilization.Geometric.RationalUnipotentRatioProof

/-! # Noncentral rational descent in a simultaneous coefficient system -/

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {K : ∀ i, Levels (G.component i).G}

/-- The identity (2.8) including finiteness of the weighted outer support. -/
def InvariantSum.EndoscopicDescent (Z : InvariantSum.{u,v,w,r} A e K)
    (C : CoefficientFamilies.{u,v,w,r} A) : Prop :=
  (Function.support fun d => Z.weight d * Z.endoscopicInner d).Finite ∧
    C.aEndEll e = Z.endoscopicValue

namespace MeasuredSystem

variable (Y : MeasuredSystem X C e rationalComponentRatio unipotentBounded)

theorem smaller_of_noncentral (hdim : DescendantDimensionStatement.{u})
    (hn : ¬ CentralΓ q A e) : Y.Smaller := by
  intro d h
  refine Or.inl (hdim rationalComponentRatio F G Q (Y.slice d h).H q (Y.rep d h).i
    (Y.rep d h).s (Y.slice d h).l (Y.slice d h).E ?_)
  exact fun hs => hn ((Y.rep d h).central_iff.mpr fun _ => hs)

variable (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases))
    (hdim : DescendantDimensionStatement.{u}) (ha : A.admissibleΓ e) (hn : ¬ CentralΓ q A e)

include ih hdim ha hn in
theorem noncentral_iff : Y.sum.EndoscopicDescent C ↔ C.aEndEll e = C.aEll e := by
  obtain ⟨hf, he⟩ := Y.endoscopic_descent_iff ih (Y.smaller_of_noncentral hdim hn)
    coefficientRecursion unipotentOutside rationalUnipotentRatio unipotentCentralProjection
    unipotentClass invariantDescent ha
  exact ⟨fun h => he.mp h.2, fun h => ⟨hf, he.mpr h⟩⟩

include ih hdim ha hn in
/-- The quasi-split normalization of the elliptic recursion suffices on the ambient group. -/
theorem noncentral_of_quasiSplit (hg : G.toMultipleGroup.IsQuasiSplit) :
    Y.sum.EndoscopicDescent C := by
  apply (Y.noncentral_iff ih hdim ha hn).mpr
  exact DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hg .elliptic e.1).1) e.2

end MeasuredSystem

end Langlands.Stabilization.Geometric.Descent
