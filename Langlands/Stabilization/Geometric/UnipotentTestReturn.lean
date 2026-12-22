import Langlands.Stabilization.Geometric.UnipotentLevel
import Langlands.Stabilization.Geometric.UnipotentLifts
import Langlands.Stabilization.Geometric.UnipotentContraction

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s q

namespace Langlands.Stabilization.Geometric

/-- Return of the elliptic coefficients on the entire unipotent range from
an unprojected coefficient relation, evaluation of the elliptic vectors
and individual measure comparisons on tensor tests. -/
def UnipotentTestReturnStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}
    (X : L.Level S) (W : L.WeylOrders) (p : A.ζ.Part A.V) (E : X.IdentityParts p)
    {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B) (a : B → ℂ)
    {C : Type s} [Fintype C] (Q : X.full.SplitLifts C) (b ρ : C → ℂ) (ind : C → B → ℂ)
    {H : L.Index → Type q} [∀ i, Fintype (H i)]
    (U : ∀ i, (X.sub i).SplitLifts (H i)) (d σ : ∀ i, H i → ℂ) (j : ∀ i, H i → B → ℂ),
    A.ζ.IsUnipotentPart A.V p →
    X.full.C.EllipticInputs → (∀ i, (X.sub i).C.EllipticInputs) →
    (∀ f, (A.C.ellipticVector p).val f = ∑ x, a x * OrbitalLift.value (P.measure x) f) →
    (∀ f, (X.full.C.ellipticVector E.full).val f = ∑ y, b y * OrbitalLift.value (Q.measure y) f) →
    (∀ i f, ((X.sub i).C.ellipticVector (E.sub i)).val f =
      ∑ y, d i y * OrbitalLift.value ((U i).measure y) f) →
    (∀ x, a x = (∑ y, b y * ρ y * ind y x) +
      ∑ᶠ i, W.ratio i * ∑ y, d i y * σ i y * j i y x) →
    (∀ y, A.D.orbital (Q.original y) ∈ A.D.Γunip) →
    (∀ i y q, q ≠ p → (L.levi i).indΓ ((L.levi i).M.D.orbital ((U i).original y)) q = 0) →
    (∀ y f, ρ y * (∑ x, ind y x * OrbitalLift.value (P.measure x) f) =
      OrbitalLift.value (Q.measure y) (X.full.P.tensor f X.unit)) →
    (∀ i y, ∃ t : (X.sub i).P.tests, (X.sub i).P.orbital ((U i).added y) t ≠ 0 ∧
      ∀ f g, (L.levi i).constantTerm f g →
        (σ i y * ∑ x, j i y x * OrbitalLift.value (P.measure x) f) * (X.sub i).P.orbital ((U i).added y) t =
          X.r i ((U i).added y) * OrbitalLift.value ((U i).measure y) ((X.sub i).P.tensor g t)) →
    ∀ γ ∈ A.D.Γunip, X.UnipotentFormulaAt W γ

end Langlands.Stabilization.Geometric
