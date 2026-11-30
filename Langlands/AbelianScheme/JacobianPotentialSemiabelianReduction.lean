import Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement
import Langlands.AbelianScheme.CurveSemistableReductionStatement
import Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement
import Langlands.AbelianScheme.SemistableJacobianNeronStatement

/-! # Potential semiabelian reduction of Jacobians from semistable reduction of curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A smooth proper geometrically connected curve stays one after base change. -/
theorem IsSmoothProperCurve.pullback_snd {S S' C : Scheme.{u}} {c : C ⟶ S}
    (hc : IsSmoothProperCurve c) (g : S' ⟶ S) :
    IsSmoothProperCurve (pullback.snd c g) := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The semistable reduction theorem for curves, the base change of the Albanese property
along a finite separable field extension and the semiabelian reduction of the Néron model of a
Jacobian with a normal semistable model give the potential semiabelian reduction of
Jacobians. -/
def JacobianPotentialSemiabelianReductionStatement : Prop :=
  CurveSemistableReductionStatement.{u} → CurveAlbaneseBaseChangeStatement.{u} →
    SemistableJacobianNeronStatement.{u} → JacobianPotentialSemiabelianStatement.{u}

/-- The extension `L'` is the one of the semistable reduction theorem; over each `W'`, the
base change of `J` to `L'` has the Albanese property of the base change of `C`, whose normal
semistable model over `W'` gives the Néron model. -/
theorem jacobianPotentialSemiabelianReduction :
    JacobianPotentialSemiabelianReductionStatement.{u} := by
  intro hS hA hN W L _ _ _ _ _ _ C c J F hc hJ
  obtain ⟨L', _, _, hfin, hsep, hW'⟩ := hS W L C c hc
  refine ⟨L', inferInstance, inferInstance, hfin, hsep, ?_⟩
  intro W' _ _ _ _ _ _ _ _ _ _
  obtain ⟨X, x, i, hx, hX, hi⟩ := hW' W'
  obtain ⟨F', -, hF'⟩ := hA L L' C c J F hfin hsep hc hJ
  exact hN W' L' X x _ _ i _ F' hx hX hi (hc.pullback_snd _) hF'

end Langlands.AbelianScheme
