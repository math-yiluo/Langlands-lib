import Langlands.Stabilization.Geometric.UnipotentInductionMatrix
import Langlands.Stabilization.Geometric.UnipotentBoundedProof

/-! # The orbital kernel and the target component of a Levi label -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

/-- Under semisimple support the kernel test detects precisely the coordinates
outside the rational unipotent labels of the specified target component.
On that component the coefficients are entries of the measured series matrix. -/
def UnipotentComponentKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} {B H : Type u} [Fintype B]
    (P : UnipotentSeries A.D B) (Q : UnipotentSeries I.M.D H),
    I.SemisimpleSupport → ∀ y : H,
    let j := I.targetIndex Q.P y
    let J := ↥(UnipotentIndices A.G A.V j)
    letI : Fintype J := P.componentFinite j
    let R := P.componentRatios j unipotentBounded
    let O := fun (d : J) (f : A.T.space) => OrbitalLift.value (R.measure d) f
    let μ := I.M.D.orbital (Q.P.rep y).orbitalClass
    let row := fun f : A.T.space => (Q.P.ratio y : ℂ) * (∑ᶠ p, (I.indΓ μ p).val f)
    let label := P.componentLabel j
    let index := fun d : J => A.D.orbital (P.P.rep (label d)).orbitalClass
    let supported := ∀ e ∈ A.D.Γunip, e ∉ Set.range index → I.resΓ e μ = 0
    let kernel := ∀ f, (∀ d, O d f = 0) → row f = 0
    let entry := fun d : J => I.seriesMatrix P Q y (label d)
    (kernel ↔ supported) ∧
    (∀ c : J → ℂ, (∀ f, row f = ∑ d : J, c d * O d f) ↔ supported ∧ ∀ d, c d = entry d) ∧
    (∀ t : J → A.T.space, (∀ d e : J, O e (t d) = if e = d then 1 else 0) →
      ∀ c : J → ℂ, (kernel ∧ ∀ d, row (t d) = c d) ↔ supported ∧ ∀ d, entry d = c d) ∧
    (¬supported → ∃ f, (∀ d, O d f = 0) ∧ row f = 1)

end Langlands.Stabilization.Geometric
