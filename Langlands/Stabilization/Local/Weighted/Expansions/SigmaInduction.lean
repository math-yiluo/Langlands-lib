import Langlands.Stabilization.Local.Weighted.Expansions.RowInduction
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicCoefficient
import Langlands.Stabilization.Local.Weighted.DescentDiagram

/-! # The identity parameter in induction of stable germ coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {s : A.Index → A.Index →₀ ℂ} {t : B.Index → B.Index →₀ ℂ}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype I] [Fintype K]

namespace StableRow

variable (Y : StableRow.{u,v,w,x,y,z} q t F N I W)

/-- Index the identity contribution by `none` in the complete endoscopic sum. -/
def entry (J : Submodule ℤ (I → ℤ)) (δ : stableFibre q t) :
    Option Y.U → rationalU F N Y.S Y.n J ⊗[ℂ] (geometricAt B q ⧸ orbitalAnn q Y.r)
  | none => Y.sigma J δ
  | some i => Y.projected i J δ

def elliptic : Option Y.U → Prop
  | none => True
  | some i => (Y.E i).datum.IsElliptic

def index : Option Y.U → ℕ
  | none => 1
  | some i => matrixCenterIndex (Y.E i).datum

end StableRow

/-- Comparison of the descent diagram with a family of stable rows.
The identity parameter projects to the identity in every lower row. -/
structure SigmaDiagram (D : LeviRootRestriction E I K)
    (Y : StableRow.{u,v,w,x,y,z} q t F N I W)
    (X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W) (H : Type h) [CommGroup H]
    extends DescentDiagram D.levis (Option Y.U) (fun l => Option (X l).U) E H where
  spaces : G = D.aG ∧ R = D.aR ∧ M = D.aM ∧ ∀ l, L l = l.val
  identity : m = 1 ∧ r = 1 ∧ ∀ l, project l none = none
  matchesTop : ∀ i, (ambientElliptic i ↔ Y.elliptic i) ∧ ambientIndex i = Y.index i
  matchesLower : ∀ l i, (leviElliptic l i ↔ (X l).elliptic i) ∧ leviIndex l i = (X l).index i

/-- The step in II.3.11 following the ordinary induction formula. Only
nonidentity elliptic parameters have a stable descent hypothesis. -/
def SigmaInductionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (q : Filter B.Index)
    (s : A.Index → A.Index →₀ ℂ) (t : B.Index → B.Index →₀ ℂ)
    (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (E : Type a) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (Y : StableRow.{u,v,w,x,y,z} q t F N I W)
    (X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W)
    (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X)
    (H : Type h) [CommGroup H] (C : SigmaDiagram D Y X H)
    (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ), D.Restricts N R →
  ∀ (J : Submodule ℤ (I → ℤ)) (δ : stableFibre p s) (δ' : stableFibre q t),
    forgetStable q t δ' = induceAt p q O.r O.hr (forgetStable p s δ) →
    let lower := fun (l : D.levis) (i : Option (X l).U) =>
      ∑ J' ∈ D.above l J, O.transport R l J' ((X l).entry J' δ i)
    (∀ i : Y.U, (Y.E i).datum.IsElliptic →
      includeGerm _ _ (Y.projected i J δ') = C.terms lower (some i)) →
    includeGerm _ _ (Y.sigma J δ') =
      ∑ l : D.levis, C.e none l • ∑ J' ∈ D.above l J, O.transport R l J' ((X l).sigma J' δ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SigmaDiagram
#check Langlands.Stabilization.Local.Weighted.Expansions.SigmaInductionStatement
