import Langlands.Stabilization.Geometric.UnipotentLevel
import Langlands.Stabilization.Geometric.UnipotentLifts

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s q

namespace Langlands.Stabilization.Geometric

/-- Project a raw unipotent coefficient relation to the invariant elliptic
coefficient at `γ`. The last two hypotheses compare one induced orbital
measure at a time, independently of the raw coefficients. -/
def UnipotentProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}
    (X : L.Level S) (W : L.WeylOrders) (γ : A.D.Γunip)
    {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B) (a : B → ℂ)
    {C : Type s} [Fintype C] (Q : X.full.SplitLifts C) (b ρ : C → ℂ) (ind : C → B → ℂ)
    {H : L.Index → Type q} [∀ i, Fintype (H i)]
    (U : ∀ i, (X.sub i).SplitLifts (H i)) (d σ : ∀ i, H i → ℂ) (j : ∀ i, H i → B → ℂ),
    P.ProjectsAt A.C a γ.val →
    X.full.C.EllipticInputs → (∀ i, (X.sub i).C.EllipticInputs) →
    (∀ k, Q.toUnipotentLifts.ProjectsAt X.full.C b (X.full.I.product γ.val k)) →
    (∀ i e, (L.levi i).resΓ γ.val e ≠ 0 → ∀ k,
      (U i).toUnipotentLifts.ProjectsAt (X.sub i).C (d i) ((X.sub i).I.product e k)) →
    (∀ x, a x = (∑ y, b y * ρ y * ind y x) +
      ∑ᶠ i, W.ratio i * ∑ y, d i y * σ i y * j i y x) →
    (∀ y, ρ y * (∑ x, ind y x * P.coord γ.val x) =
      (if A.D.orbital (Q.original y) = γ.val then (1 : ℂ) else 0) *
        ((Q.ratio y : ℂ) * X.full.P.unramifiedOrbital X.unit (Q.added y))) →
    (∀ i y, σ i y * (∑ x, j i y x * P.coord γ.val x) =
      (L.levi i).resΓ γ.val ((L.levi i).M.D.orbital ((U i).original y)) *
        (((U i).ratio y : ℂ) * X.r i ((U i).added y))) →
    X.UnipotentFormulaAt W γ.val

end Langlands.Stabilization.Geometric
