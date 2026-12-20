import Langlands.Endoscopy.CoTempered.StarEquation
import Langlands.Endoscopy.CoTempered.MainDiagram
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The selected standard module in AGIKMS Lemma 6.4.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped TensorProduct

universe u g r i o y

namespace StarData
variable (D : StarData.{u,g,r,i,o})

/-- A quotient map from the selected standard module onto `π` whose kernel
contains every proper subrepresentation. -/
def LargestProper : Prop :=
  ∃ q : D.std.act.IntertwiningMap D.π.representation, Function.Surjective q ∧
    ∀ N : Subrepresentation D.std.act, N ≠ ⊤ → N ≤ q.ker

end StarData

namespace StarMaps
variable {D : StarData.{u,g,r,i,o}} (M : StarMaps D)

/-- Staged coordinates on the top induction. A section of the top induction
becomes a function on the ambient group with values in the tensor product of
the general linear part `U` and the middle representation `Y` of the group of
the tempered residual member. The selected standard module has values in
`U ⊗ τ`, and the inclusion `ι : τ → Y` gives its embedding. The top operator
acts on values by the operator `glOp` on the general linear part tensored with
the operator `midOp` on the middle representation. -/
structure TopStages where
  U : Type y
  [addU : AddCommGroup U]
  [moduleU : Module ℂ U]
  Y : SmoothRep.{0,g,y} ℂ D.residual.group.X
  ι : D.τ.representation.IntertwiningMap Y.representation
  glOp : Module.End ℂ U
  midOp : Y.representation.IntertwiningMap Y.representation
  view : M.P₂.Sec →ₗ[ℂ] (D.G → U ⊗[ℂ] Y)
  faithful : Function.Injective view
  viewStd : D.std.Sec →ₗ[ℂ] (D.G → U ⊗[ℂ] D.τ)
  viewInto : ∀ v x, view (M.into v) x =
    TensorProduct.map LinearMap.id ι.toLinearMap (viewStd v x)
  viewTop : ∀ f x, view (M.top f) x =
    TensorProduct.map glOp midOp.toLinearMap (view f x)

attribute [instance] TopStages.addU TopStages.moduleU

end StarMaps

/-- AGIKMS Lemma 6.4.3 for the selected standard module, from the inputs used
in its proof. -/
def SelectedStandardStatement : Prop :=
  ∀ (D : StarData.{u,g,r,i,o}) (M : StarMaps D) (C : MainDiagram.Column M.P₂ D.I),
    M.vertical = C.vertical →
    D.LargestProper →
    (∃ v, C.reorder (M.into v) ≠ 0) →
    HasJordanHolderMultiplicity (Rep.of D.std.act) D.π.obj 1 →
    (∃ S : Subrepresentation M.P₂.act, IsCompl M.into.range S ∧
      HasJordanHolderMultiplicity (Rep.of S.toRepresentation) D.π.obj 0) →
    (∀ m, HasJordanHolderMultiplicity (Rep.of M.P₂.act) D.π.obj m →
      HasJordanHolderMultiplicity (Rep.of C.P₁.act) D.π.obj m) →
    ∀ T : StarMaps.TopStages.{u,g,r,i,o,y} M, T.glOp = 1 → (Even D.b → T.midOp = 1) →
      (¬ Even D.b → ∀ x, T.midOp (T.ι x) = D.residualValue • T.ι x) →
      M.Specialization

end Langlands.Endoscopy.CoTempered
