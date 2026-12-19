import Langlands.Endoscopy.Weighted.DescentCorootData
import Langlands.Endoscopy.Weighted.DescentCoefficient
import Langlands.Endoscopy.Weighted.FixedCenterIndices

/-! # From the placed fixed centres in (20) to the two lattice indices -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {D Dbar E L H A B : BasedDatum.{0,0,0}}
    {Γ : Type*} [Group Γ] [Finite Γ] {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
    {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L} {iH : DualPlacement Dbar H}
    {sE : Γ →* basedAutomorphisms E.datum E.base}
    {sL : Γ →* basedAutomorphisms L.datum L.base}
    {sH : Γ →* basedAutomorphisms H.datum H.base}
    {f : Dbar.Y →+ D.Y} {M : LeviPair ρ}

/-- Realization of the two intersections and the common denominator,
with the hypotheses for `DescentCoefficientStatement` at the computed coefficients. -/
def DescentCoefficientInputs (c : DescentCorootData iE iL iH sE sL sH f M)
    (P : FixedCenterDiagram (DualTorus D) (DualTorus Dbar)) (d : ℝ) : Prop :=
  let ev := iE.fixedEvaluation sE
  let K := P.U.comap ev
  (∃ Ω : Type, Nonempty (Fintype Ω) ∧ Nonempty (SimpleCorootMatching M Ω)) ∧
  (∃ e : ↥(c.S₁ ⊔ c.S₂) →+ (B.YQ ⧸ M.relations), Function.Injective e ∧
    (c.S₁.addSubgroupOf (c.S₁ ⊔ c.S₂)).map e = M.S₁ ∧
    (c.S₂.addSubgroupOf (c.S₁ ⊔ c.S₂)).map e = M.S₂) ∧
  Function.Injective ev ∧ ev.range = P.T₀ ∧
  (latticeAnnihilator c.S₁).map ev = P.B ∧ (latticeAnnihilator c.S₂).map ev = P.A ∧
  K.map ev = P.U ∧
  K ≤ latticeAnnihilator c.S₁ ∧ K ≤ latticeAnnihilator c.S₂ ∧
  K.IsFiniteRelIndex (latticeAnnihilator c.S₁) ∧ K.IsFiniteRelIndex (latticeAnnihilator c.S₂) ∧
  K.relIndex (latticeAnnihilator c.S₁) = P.U.relIndex P.B ∧
  K.relIndex (latticeAnnihilator c.S₂) = P.U.relIndex P.A ∧
  P.cJ d ≠ 0 ∧ P.cI d / P.cJ d = (dualIndexRatio c.S₁ c.S₂ K : ℝ)

/-- Apply the subgroup calculation with coroot equations in the actual ambient tori.
The common real Jacobian is `d`. -/
def PlacedDescentCoefficientStatement
    (c : DescentCorootData iE iL iH sE sL sH f M) : Prop :=
  ∀ P : FixedCenterDiagram (DualTorus D) (DualTorus Dbar),
    P.Mε = iE.fixedCenter sE → P.Lε = iL.fixedCenter sL → P.barLs = iH.fixedCenter sH →
    P.τ = dualProjection f → P.T₀ = dualNeutral D P.Mε → P.U = dualNeutral D P.Lε →
    P.V.relIndex P.M' ≠ 0 → P.barL.relIndex P.barLs ≠ 0 → P.fiberIndex ≠ 0 →
    ∀ d : ℝ, d ≠ 0 → DescentCoefficientInputs c P d

end Langlands.Endoscopy.Weighted
