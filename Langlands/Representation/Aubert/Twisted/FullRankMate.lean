import Langlands.Representation.Aubert.Twisted.InductionChart
import Langlands.Representation.Aubert.Twisted.RankMateIso

/-! # Opposite induction for the full signed terminal quotient at fixed rank -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
universe u v
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.Twisted.IndexTwo.ChartFunctor

private def liftMap {M G B X : Type u} [Group M] [TopologicalSpace M] [Group G] [TopologicalSpace G]
    [Group B] [TopologicalSpace B] [Group X] [TopologicalSpace X] {L : Subgroup M} {H : Subgroup G}
    {d : IndexTwo L} {D : IndexTwo H} {c : B ≃ₜ* L} {e : X ≃ₜ* H} {σ : B ≃ₜ* B} {θ : X ≃ₜ* X}
    {F F' : SmoothRep.{0,u,v} ℂ M ⥤ SmoothRep.{0,u,v} ℂ G}
    {I I' : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ X}
    (U : ChartFunctor d D c e σ θ F I) (V : ChartFunctor d D c e σ θ F' I')
    (P : ObjectProperty (SmoothRep.{0,u,v} ℂ B))
    (a : P.ι ⋙ I ≅ P.ι ⋙ I') (z : ℂ) (ho : IsOpen (H : Set G)) (hz : z * z = 1)
    (f : ∀ Y : P.FullSubcategory, (P.ι ⋙ I).obj Y ⟶ (P.ι ⋙ I').obj Y)
    (hf : ∀ Y, a.hom.app Y = f Y)
    (h : ∀ (Y : P.FullSubcategory) (S : Transport σ Y.obj Y.obj),
      Transport.SignedSquare (U.transport S) (V.transport S) (f Y) (f Y) z) :
    (coefficients c P).ι ⋙ F ≅ (coefficients c P).ι ⋙ F' ⋙ D.signTwist z ho := by
  refine U.lift V P a z ho hz ?_
  intro Y S
  have ha : (a.app Y).hom = f Y := hf Y
  rw [ha]
  exact h Y S

private theorem compSquare {M G B X : Type u} [Group M] [TopologicalSpace M] [Group G] [TopologicalSpace G]
    [Group B] [TopologicalSpace B] [Group X] [TopologicalSpace X] {L : Subgroup M} {H : Subgroup G}
    {d : IndexTwo L} {D : IndexTwo H} {c : B ≃ₜ* L} {e : X ≃ₜ* H} {σ : B ≃ₜ* B} {θ : X ≃ₜ* X}
    {F F' : SmoothRep.{0,u,v} ℂ M ⥤ SmoothRep.{0,u,v} ℂ G}
    {I I' : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ X}
    {J : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ G}
    {J' : SmoothRep.{0,u,v} ℂ M ⥤ SmoothRep.{0,u,v} ℂ M}
    {R : SmoothRep.{0,u,v} ℂ X ⥤ SmoothRep.{0,u,v} ℂ X}
    {R' : SmoothRep.{0,u,v} ℂ B ⥤ SmoothRep.{0,u,v} ℂ B}
    (U : ChartFunctor d D c e σ θ F I) (V : ChartFunctor D D e e θ θ J R)
    (U' : ChartFunctor d d c c σ σ J' R') (V' : ChartFunctor d D c e σ θ F' I')
    {A : SmoothRep.{0,u,v} ℂ B} (S : Transport σ A A)
    (f : R.obj (I.obj A) ⟶ I'.obj (R'.obj A)) (z : ℂ)
    (L₁ : Transport θ (R.obj (I.obj A)) (R.obj (I.obj A)))
    (L₂ : Transport θ (I'.obj (R'.obj A)) (I'.obj (R'.obj A)))
    (h₁ : V.transport (U.transport S) = L₁) (h₂ : V'.transport (U'.transport S) = L₂)
    (h : Transport.SignedSquare L₁ L₂ f f z) :
    Transport.SignedSquare ((U.comp V).transport S) ((U'.comp V').transport S) f f z := by
  subst L₁ L₂
  exact h

end Langlands.Aubert.Twisted.IndexTwo.ChartFunctor

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep
open Twisted

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

private def terminalChart [LinearOrder (SimpleRoot i ν)] [Mono i.hom.hom.left]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    {X : Type u} [Group X] [TopologicalSpace X] {O : Subgroup X}
    [LocallyCompactSpace O] [NonarchimedeanGroup O] {D : IndexTwo O}
    (C : D.TerminalData (SimpleRoot i ν)) (e : RationalPoint k G.X ≃ₜ* O)
    (F : rationalFamilyTwist hG i ν hi hν) (t : ℕ) :
    letI := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
    ∀ (_m : C.Coordinates e (rationalFaceFamily hG i ν hi hν) F)
      (_hθ : ∀ x, e (F.θ x) = D.conjugation (e x)),
      IndexTwo.ChartFunctor D D e e F.θ F.θ
        (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card (SimpleRoot i ν) - t))
        (rationalAubertRankFunctor.{u,v} hG i ν hi hν t) := by
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  intro m hθ
  let U := C.functorChart.{u,max (u+1) v} e (rationalFaceFamily hG i ν hi hν) F m hθ
    (Fintype.card (SimpleRoot i ν) - t)
  exact ⟨hθ, hθ, fun S => rationalRankTransport.{u,v} hG i ν hi hν F S t,
    fun S T f => rationalRankTransport_square.{u,v} hG i ν hi hν F t S T f f, U.iso, U.component⟩

variable (K : Finset (SimpleRoot i ν)) [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "roots" => relativeRootSystem k G hG T i hi
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ
section
variable [LinearOrder (SimpleRoot i ν)] [Mono i.hom.hom.left] [Fintype (Weyl i)]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)] [T2Space (RationalPoint k G.X)]
  [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
variable (hex : RationalAubertExactStatement.{u,v})
  (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
    repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
    repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation)
  (t : ℕ) (ht : t ≤ K.card)

variable (H : rationalFaceAction hG i ν hi hν K n hn ζ hζ)
local notation "cmp" => rationalFaceComparison hG i ν hi hν K n hn ζ hζ
local notation "z" => rationalExteriorSign hG i ν hi hν K n hn ζ hζ H
local notation "A₀" => rationalFaceFamily hG i ν hi hν
local notation "Z₀" => rationalFaceFamily hL (iL) ν hiL hνL

variable {X : Type u} [Group X] [TopologicalSpace X] [LocallyCompactSpace X] [NonarchimedeanGroup X]
  {O : OpenSubgroup X} [LocallyCompactSpace O.toSubgroup] [NonarchimedeanGroup O.toSubgroup]
  {M : Subgroup X} [LocallyCompactSpace (O.toSubgroup.subgroupOf M)]
  [NonarchimedeanGroup (O.toSubgroup.subgroupOf M)]
  (D : IndexTwo O.toSubgroup) (R Q : IndexTwo.Parabolic O M) (hε : D.ε ∈ M)
  (e : RationalPoint k G.X ≃ₜ* O.toSubgroup)
  (hp : ∀ x, x ∈ parabolic i ν K ↔ (e x).val ∈ R.P)
  (hm : ∀ x, x ∈ levi i ν K ↔ (e x).val ∈ M)
  (hu : ∀ x, x ∈ unipotent i ν K ↔ (e x).val ∈ R.U)
  (hq : ∀ x, x ∈ oppositeParabolic i ζ ↔ (e x).val ∈ Q.P)
  (hv : ∀ x, x ∈ oppositeUnipotent i ζ ↔ (e x).val ∈ Q.U)
  (C : D.TerminalData (SimpleRoot i ν))
  (W : (D.levi M hε).TerminalData (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν))

local notation "c" => IndexTwo.Parabolic.chartLevi (M := M) e bK hm

omit [T2Space (RationalPoint k G.X)] in
private theorem sign_square : z * z = 1 := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  have orient : z = orientationSign H.outer.a (exteriorRoots (cmp).e) := rfl
  rw [orient]
  exact orientationSign_mul_self _ _

private theorem coefficient_square :
    letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
    letI := (hiL).isSplitSubtorus.mono
    letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
    ∀ (L : LeviCompatibility (parabolic i ν K) (unipotent i ν K) bK H.outer.θ H.inner.θ)
      (_hinv : Function.Involutive H.outer.θ) (A : aubertReps.{u,v} hL)
      (hA : (rationalFiniteRank.{u,v} hG i ν hi hν t)
        ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A))
      (S : Transport H.inner.θ A A),
      Transport.SignedSquare
        (rationalRankTransport.{u,v} hG i ν hi hν H.outer
          (LeviCompatibility.induce.{u,max (u+1) v} (Q := oppositeParabolic i ζ)
            (N := oppositeUnipotent i ζ) (M := levi i ν K) (b := bK) H.levi (opp) (closedN) S) t)
        (L.induce.{u,max (u+1) v} (std K) (closedU K)
          (rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner S t))
        (rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht A hA)
        (rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht A hA) z := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  intro L hinv A hA S
  have sq := rationalRankMate_component.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht H L hinv
    (A := A) (B := A) hA hA S
  exact sq

/-- The actual full induction comparison in rank `t`. On the target, twist
standard induction by the sign of the permutation outside the longest face. -/
def rationalFullRankInductionIso :
    letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
    letI := (hiL).isSplitSubtorus.mono
    letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
    let S := IndexTwo.ChartFunctor.coefficients c (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t)
    ∀ (_m : C.Coordinates e (A₀) H.outer) (_l : W.Coordinates c (Z₀) H.inner)
      (_vP : LeviCompatibility (parabolic i ν K) (unipotent i ν K) bK H.outer.θ H.inner.θ)
      (_hθ : ∀ x, e (H.outer.θ x) = D.conjugation (e x)),
    S.ι ⋙ normalizedInductionFunctor.{u,max (u+1) v} Q.dec Q.closed ⋙
        C.fullFunctor.{u,u,max (u+1) v} (Fintype.card (SimpleRoot i ν) - t) ≅
      S.ι ⋙ W.fullFunctor.{u,u,max (u+1) v} (Fintype.card (SimpleRoot (iL) ν) - t) ⋙
        normalizedInductionFunctor.{u,max (u+1) v} R.dec R.closed ⋙ D.signTwist z C.isOpen := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  intro S m l vP hθ
  have hinv : Function.Involutive H.outer.θ := by
    intro x
    apply e.injective
    exact (hθ _).trans ((congrArg D.conjugation (hθ x)).trans (D.conjugation_conjugation _))
  have hz := sign_square hG i ν hi hν K ζ hζ n hn H
  let uQ := Q.functorChart.{u,max (u+1) v} D hε (opp) (closedN) e bK hq hm hv H.levi hθ
  let uP := R.functorChart.{u,max (u+1) v} D hε (std K) (closedU K) e bK hp hm hu vP hθ
  let uG := terminalChart.{u,v} hG i ν hi hν C e H.outer t m hθ
  let uM := terminalChart.{u,v} hL (iL) ν hiL hνL W c H.inner t l uP.input
  let hY := fun Y : (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).FullSubcategory =>
    rationalOppositeInduction_finiteRank.{u,v} hG i ν hi hν K ζ hζ t Y.obj Y.property
  let step₀ := (uQ.comp uG).liftMap (uM.comp uP) (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t)
  let step₁ := step₀
    (rationalRankInductionIso.{u,v} hG i ν hi hν K ζ hζ n hn hex hs t ht) z C.isOpen hz
  let step₂ := step₁
    (fun Y => rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht Y.obj (hY Y))
  have identification := rationalRankInductionIso_hom.{u,v} hG i ν hi hν K ζ hζ n hn hex hs t ht
  have signed := fun Y : (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).FullSubcategory =>
    coefficient_square.{u,v} hG i ν hi hν K ζ hζ n hn hex hs t ht H vP hinv Y.obj (hY Y)
  refine step₂ ?_ ?_
  · with_reducible exact identification
  · intro Y T
    have sq := signed Y T
    let left := rationalRankTransport.{u,v} hG i ν hi hν H.outer
      (LeviCompatibility.induce.{u,max (u+1) v} (Q := oppositeParabolic i ζ)
        (N := oppositeUnipotent i ζ) (M := levi i ν K) (b := bK) H.levi (opp) (closedN) T) t
    let right := vP.induce.{u,max (u+1) v} (std K) (closedU K)
      (rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner T t)
    have h₁ : uG.transport (uQ.transport T) = left := rfl
    have h₂ : uP.transport (uM.transport T) = right := rfl
    let bridge := IndexTwo.ChartFunctor.compSquare uQ uG uM uP T
    let finish := bridge (rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht Y.obj (hY Y))
      z left right h₁ h₂
    refine finish ?_
    with_reducible_and_instances exact sq

end
end Langlands.Aubert.General.RationalPointFamily
