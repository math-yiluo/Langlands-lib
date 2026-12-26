import Langlands.Endoscopy.Weighted.DiagonalBranchProduct
import Langlands.Endoscopy.Weighted.SimpleBaseTransfer

/-! # The unweighted mass at a diagonal branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.Branch
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial
open scoped ValuativeRel

universe u t v' v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} {L : E.LocalData A π e}
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ} {hc : E.HasChamber}
  {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type v'} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ)
  (X : L.DecomposedPlace hw hg hc δ (B.twist.d.comp P.deck))
  (hΔ : ¬ p ∣ Nat.card Δ) (he : InvariantFrame σ e)
  (hf : LocalFaceModelStatement.{t,v',a,b,c} δ p)
  (hs : SimpleBaseTransferStatement.{t,v',v,a,b,c,w} δ p)
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}
  (R : TameResultant B.k D.datum E.endoscopicDatum)
  (simple : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

/-- The arithmetic chart and models determine a measured branch assuming
local face comparison and unweighted transfer at the three base orders. -/
def measure : B.MeasuredBranch.{u,t,v'} L hw hg hc x R where
  K := K
  Δ := Δ
  δ := δ
  tame := hΔ
  P := P
  X := X
  simple := simple
  mass b hv hb := by
    obtain ⟨Z, hz⟩ := toralOrbit_surjective S b.val
    obtain ⟨Y⟩ := E.base_atPlace_nonempty L.C.invariantCut δ (B.twist.d.comp P.deck) e hc hw hΔ
    exact X.commonMass_of_simple_counts Y b he hf hz B.data.T R hb hv simple
      (hs E _ X.U hw hg hΔ hc he X.normalized Y b Z hz hb)

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.Branch
