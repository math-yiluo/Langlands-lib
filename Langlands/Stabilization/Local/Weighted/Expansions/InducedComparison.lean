import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReduction
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicInduction
import Langlands.Stabilization.Local.Weighted.Expansions.SourceFibre

/-! # The proper Levi reduction for induced endoscopic coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {B : Tests.{u,v}} {q : Filter B.Index} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I I' : Type} [Fintype I] [Fintype I']
  {M : WeightedTransfer B W} {Q : CoefficientTransfer q M F I I'}
  {Y : EndoscopicRow.{u,v,w,x,y} Q N}

/-- Retain just the ordinary part of the row for use in `OrbitRows`.
There are no summands of a stable recursion in this construction. -/
def OrbitalWeights.ordinaryRow (O : OrbitalWeights.{u,v,w,x,y,z} Y) :
    StableRow.{u,v,w,0,y,z} q (diagonalRows B) F N I W where
  B := Y.B
  r := Y.r
  κ := O.ι
  D := O.basis
  S := Y.S
  n := Y.n
  b := O.weight
  hb := O.mem
  U := Empty
  E := Empty.elim
  S' := Empty.elim
  B' := Empty.elim
  r' := fun i => i.elim
  hU := fun _ i => i.val.elim
  ha := fun _ i => i.val.elim
  smaller := fun _ i => i.val.elim

/-- The two parallel induction diagrams of III.7.4, for one stable
inducing distribution. `A` is the smaller Levi test space. -/
structure InducedCase (O : OrbitalWeights.{u,v,w,x,y,z} Y) (δ : stableFibre Q.p' Q.s) where
  A : Tests.{u,v}
  p : Filter A.Index
  K : Type
  K' : Type
  [fk : Fintype K]
  [fk' : Fintype K']
  L : WeightedTransfer A W
  P : CoefficientTransfer p L F K K'
  E : Type a
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  D : LeviRootRestriction E I K
  strict : D.aM < D.aR
  X : D.levis → EndoscopicRow.{u,v,w,x,y} P N
  H : Type h
  [group : CommGroup H]
  C : EndoscopicDiagram D Y X H
  lower : ∀ l, OrbitalWeights.{u,v,w,x,y,z} (X l)
  orbits : OrbitRows.{u,v,w,0,y,z,a,b} D O.ordinaryRow (fun l => (lower l).ordinaryRow)
  same : orbits.r = C.constant
  τ : stableFibre P.p' P.s
  induced : C.stable τ = δ
  R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ
  restricts : D.Restricts N R

attribute [instance] InducedCase.fk InducedCase.fk' InducedCase.norm InducedCase.inner
  InducedCase.fd InducedCase.group

namespace InducedCase

variable {O : OrbitalWeights.{u,v,w,x,y,z} Y} {δ : stableFibre Q.p' Q.s}
  (U : InducedCase.{u,v,w,x,y,z,a,b,h} O δ)

/-- Lower comparison is needed only for proper ambient Levi spaces. -/
def ProperComparison : Prop :=
  ∀ l : U.D.levis, l.val ≠ U.D.aG → ∀ J' ∈ classes (U.X l).S (U.X l).n,
    rhoEndoscopicJ (U.X l) J' U.τ = (U.lower l).rho J' (U.P.fibre U.τ)

/-- The stable induction formulas in primed coordinates. -/
def StableInduction (J : Submodule ℤ (I → ℤ)) : Prop :=
  ∀ i, Y.source i J (U.C.stable U.τ) = ∑ l : U.D.levis,
    U.C.e i l • U.C.projected U.R J U.τ l i (U.C.project l i) rfl

end InducedCase

/-- Linear reduction of II.3.8 for induced input, using II.3.10 and II.3.12. -/
def InducedComparisonStatement : Prop :=
  ∀ (B : Tests.{u,v}) (q : Filter B.Index) (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (I I' : Type) [Fintype I] [Fintype I'] (M : WeightedTransfer B W)
    (Q : CoefficientTransfer q M F I I') (Y : EndoscopicRow.{u,v,w,x,y} Q N)
    (O : OrbitalWeights.{u,v,w,x,y,z} Y) (δ : stableFibre Q.p' Q.s)
    (U : InducedCase.{u,v,w,x,y,z,a,b,h} O δ),
    (∀ l : U.D.levis, l.val ≠ U.D.aG) ∧
    (U.ProperComparison → ∀ J, U.StableInduction J →
      rhoEndoscopicJ Y J δ = O.rho J (Q.fibre δ))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InducedComparisonStatement
