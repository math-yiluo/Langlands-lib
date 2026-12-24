import Langlands.Representation.Aubert.Twisted.ChartFunctor
import Langlands.Representation.Aubert.Twisted.TerminalMate

/-! # Full induction and the terminal comparison in connected coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory
universe u v

namespace Langlands.Aubert.Twisted.IndexTwo
open General General.FaceStage

variable {G X : Type u} [Group G] [TopologicalSpace G] [Group X] [TopologicalSpace X]
    [LocallyCompactSpace X] [NonarchimedeanGroup X]

namespace TerminalData
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {ι : Type u} [LinearOrder ι] {D : IndexTwo H} (C : D.TerminalData ι)
    (e : X ≃ₜ* H) (B : Complex.ParabolicFamily ι X) (J : FamilyTwist B.P B.M B.U)

/-- Subgroup tests and equality of the permutations for a specified chart. -/
structure Coordinates : Prop where
  parabolic : ∀ s x, x ∈ B.P s ↔ e x ∈ C.P s
  levi : ∀ s x, x ∈ B.M s ↔ e x ∈ C.M s
  radical : ∀ s x, x ∈ B.U s ↔ e x ∈ C.U s
  roots : C.action.a = J.a

variable [Fintype ι]

/-- The terminal quotient with its actual outside action and its connected chart. -/
def functorChart (m : C.Coordinates e B J) (hθ : ∀ x, e (J.θ x) = D.conjugation (e x)) (k : ℕ) :
    ChartFunctor D D e e J.θ J.θ (C.fullFunctor.{u,u,v} k) (terminal.{u,u,v} B k) where
  input := hθ
  output := hθ
  transport S := Transport.onTerminal.{u,u,v} B J S k
  square S T f h := Transport.onTerminal_square.{u,u,v} B J k S T f f h
  iso := C.chartIso.{u,v} ⟨e,m.parabolic,m.levi,m.radical⟩ k
  component A x := (C.chartIso_component.{u,v} ⟨e,m.parabolic,m.levi,m.radical⟩ J hθ m.roots A k x).symm

end TerminalData

namespace Parabolic

variable {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup) {M : Subgroup G}
    (R : Parabolic K M) (hε : D.ε ∈ M)
    {B : Type u} [Group B] [TopologicalSpace B]
    {P L U : Subgroup X} (d : IsSemidirectDecomposition P L U) (hc : IsClosed (U : Set X))
    (e : X ≃ₜ* K.toSubgroup) (b : B ≃ₜ* L)
    (hp : ∀ x, x ∈ P ↔ e x ∈ R.P.subgroupOf K.toSubgroup)
    (hm : ∀ x, x ∈ L ↔ e x ∈ M.subgroupOf K.toSubgroup)
    (hu : ∀ x, x ∈ U ↔ e x ∈ R.U.subgroupOf K.toSubgroup)
    {θ : X ≃ₜ* X} {σ : B ≃ₜ* B} (V : LeviCompatibility P U b θ σ)
    (hθ : ∀ x, e (θ x) = D.conjugation (e x))

local notation "c" => chartLevi e b hm

omit [LocallyCompactSpace X] [NonarchimedeanGroup X] in
include V hθ in
theorem chartLevi_component (y : B) :
    c (σ y) = (D.levi M hε).conjugation (c y) := by
  apply Subtype.ext
  apply Subtype.ext
  change (e (b (σ y)) : G) = (D.conjugation (e (b y)) : G)
  rw [← V.chart, hθ]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]

/-- Full normalized induction with connected Levi coordinates when the Levi
contains the distinguished involution. -/
def functorChart : ChartFunctor (D.levi M hε) D c e σ θ
    (normalizedInductionFunctor.{u,max u v} R.dec R.closed) (coarseInduction.{u,v} d hc b) where
  input := chartLevi_component D hε e b hm V hθ
  output := hθ
  transport S := V.induce.{u,v} d hc S
  square S T f h y := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact h (coarseEval.{u,v} d hc b _ y (θ.symm x))
  iso := NatIso.ofComponents (R.stableChartIso.{u,v} D hε d hc e b hp hm hu)
    (fun f => R.stableChartIso_natural.{u,v} D hε d hc e b hp hm hu f)
  component A := R.stableChartIso_component.{u,v} D hε d hc e b hp hm hu A V hθ
    (chartLevi_component D hε e b hm V hθ)

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    [LocallyCompactSpace B] [NonarchimedeanGroup B]
    {Q N : Subgroup X} (R' : Parabolic K M) (q : IsSemidirectDecomposition Q L N)
    (hn : IsClosed (N : Set X))
    (hq : ∀ x, x ∈ Q ↔ e x ∈ R'.P.subgroupOf K.toSubgroup)
    (hv : ∀ x, x ∈ N ↔ e x ∈ R'.U.subgroupOf K.toSubgroup)
    {ι κ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
    (C : D.TerminalData ι) (W : (D.levi M hε).TerminalData κ)
    (A : Complex.ParabolicFamily ι X) (Z : Complex.ParabolicFamily κ B)
    (F : FamilyTwist A.P A.M A.U) (J : FamilyTwist Z.P Z.M Z.U)
    (m : C.Coordinates e A F)
    (vP : LeviCompatibility P U b F.θ J.θ) (vQ : LeviCompatibility Q N b F.θ J.θ)
    (hF : ∀ x, e (F.θ x) = D.conjugation (e x))
    (k r : ℕ) (S : ObjectProperty (SmoothRep.{0,u,max u v} ℂ B))

/-- A signed connected comparison from the terminal functor on `Q`-induction
to `P`-induction of the Levi terminal functor, lifted to the full groups. -/
def terminalInductionIso
    (leviCoords : W.Coordinates (chartLevi e b hm) Z J)
    (a : S.ι ⋙ coarseInduction.{u,v} q hn b ⋙ terminal.{u,u,v} A k ≅
      S.ι ⋙ terminal.{u,u,v} Z r ⋙ coarseInduction.{u,v} d hc b)
    (z : ℂ) (hz : z * z = 1)
    (ha : ∀ (Y : S.FullSubcategory) (T : Transport J.θ Y.obj Y.obj)
        (x : (terminal.{u,u,v} A k).obj ((coarseInduction.{u,v} q hn b).obj Y.obj)),
      (vP.induce.{u,v} d hc (Transport.onTerminal.{u,u,v} Z J T r)).lin
          (SmoothRep.hom (a.app Y).hom x) =
        z • SmoothRep.hom (a.app Y).hom
          ((Transport.onTerminal.{u,u,v} A F (vQ.induce.{u,v} q hn T) k).lin x)) :
    (ChartFunctor.coefficients c S).ι ⋙ normalizedInductionFunctor.{u,max u v} R'.dec R'.closed ⋙
        C.fullFunctor.{u,u,v} k ≅
      (ChartFunctor.coefficients c S).ι ⋙ W.fullFunctor.{u,u,v} r ⋙
        normalizedInductionFunctor.{u,max u v} R.dec R.closed ⋙ D.signTwist z C.isOpen :=
  let uQ := R'.functorChart.{u,v} D hε q hn e b hq hm hv vQ hF
  let uP := R.functorChart.{u,v} D hε d hc e b hp hm hu vP hF
  let uG := C.functorChart.{u,v} e A F m hF k
  let uM := W.functorChart.{u,v} c Z J leviCoords uP.input r
  (uQ.comp uG).lift (uM.comp uP) S a z C.isOpen hz ha

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
