import Langlands.Representation.Aubert.Twisted.RankFace
import Langlands.Representation.Aubert.Twisted.RankFaceIso
import Langlands.Representation.Aubert.Twisted.TerminalMate
import Langlands.Representation.Aubert.General.DynamicInductionNormalization
import Langlands.Representation.Aubert.General.RationalUnipotentRegularity

/-! # Component action on the opposite induction mate in a fixed rank -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
universe u v
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.Twisted

/-- Transport across a pair of morphisms with a prescribed scalar. -/
def Transport.SignedSquare {G : Type u} [Group G] [TopologicalSpace G]
    {θ : G ≃ₜ* G} {X X' Y Y' : SmoothRep.{0,u,v} ℂ G}
    (S : Transport θ X X') (T : Transport θ Y Y') (f : X ⟶ Y) (g : X' ⟶ Y') (z : ℂ) : Prop :=
  ∀ x : X, T.lin (SmoothRep.hom f x) = z • SmoothRep.hom g (S.lin x)

open General General.FaceStage

variable {G B : Type u} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  {θ : G ≃ₜ* G} {σ : B ≃ₜ* B} [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P Q M U N : Subgroup G} (b : B ≃ₜ* M)
  (p : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
  (hU : IsUnimodularModulus U hu)
  (q : IsSemidirectDecomposition Q M N) (hn : IsClosed (N : Set G))
  (hN : IsUnimodularModulus N hn)
  {A A' : SmoothRep.{0,u,max u v} ℂ B}

/-- Signed Jacquet squares pass to direct mates for a Levi functor that
acts naturally on transports. -/
theorem directMate_signedSquare (E : SmoothRep.{0,u,max u v} ℂ B ⥤ SmoothRep.{0,u,max u v} ℂ B)
    (W : ∀ {Y Z : SmoothRep.{0,u,max u v} ℂ B}, Transport σ Y Z → Transport σ (E.obj Y) (E.obj Z))
    (hW : ∀ {Y Y' Z Z' : SmoothRep.{0,u,max u v} ℂ B} (V : Transport σ Y Y') (V' : Transport σ Z Z')
      (f : Y ⟶ Z) (g : Y' ⟶ Z'), (∀ x, V'.lin (SmoothRep.hom f x) = SmoothRep.hom g (V.lin x)) →
      ∀ y, (W V').lin (SmoothRep.hom (E.map f) y) = SmoothRep.hom (E.map g) ((W V).lin y))
    (R : LeviCompatibility P U b θ σ) (L : LeviCompatibility Q N b θ σ)
    (D : SmoothRep.{0,u,max u v} ℂ G ⥤ SmoothRep.{0,u,max u v} ℂ G)
    (f : coarseJacquet q hn b ⋙ E ⟶ D ⋙ coarseJacquet p hu b)
    (O : ∀ {Y Z : SmoothRep.{0,u,max u v} ℂ G}, Transport θ Y Z → Transport θ (D.obj Y) (D.obj Z))
    (S : Transport σ A A')
    (hf : IsIso (f.app ((coarseInduction.{u,v} q hn b).obj A)))
    (hf' : IsIso (f.app ((coarseInduction.{u,v} q hn b).obj A'))) (z : ℂ) (hz : z * z = 1)
    (he : ∀ {X X' : SmoothRep.{0,u,max u v} ℂ G} (V : Transport θ X X')
      (y : E.obj ((coarseJacquet q hn b).obj X)),
      (R.restrict p hu (O V)).lin (SmoothRep.hom (f.app X) y) =
        z • SmoothRep.hom (f.app X') ((W (L.restrict q hn V)).lin y)) :
    (O (L.induce.{u,v} q hn S)).SignedSquare (R.induce.{u,v} p hu (W S))
      (directMate (coarseAdjunction.{u,v} p hu b hU) (coarseAdjunction.{u,v} q hn b hN) E A
        (X := D.obj ((coarseInduction.{u,v} q hn b).obj A))
        (inv (f.app ((coarseInduction.{u,v} q hn b).obj A))))
      (directMate (coarseAdjunction.{u,v} p hu b hU) (coarseAdjunction.{u,v} q hn b hN) E A'
        (X := D.obj ((coarseInduction.{u,v} q hn b).obj A'))
        (inv (f.app ((coarseInduction.{u,v} q hn b).obj A')))) z := by
  let T := O (L.induce.{u,v} q hn S)
  let e := asIso (f.app ((coarseInduction.{u,v} q hn b).obj A))
  let e' := asIso (f.app ((coarseInduction.{u,v} q hn b).obj A'))
  let c := (coarseAdjunction.{u,v} q hn b hN).counit
  let V := L.restrict q hn (L.induce.{u,v} q hn S)
  have hc := hW V S (c.app A) (c.app A') (L.counit.{u,v} q hn hN S)
  have hi := Transport.inv_square (W V) (R.restrict p hu T) e e' z z hz (he (L.induce.{u,v} q hn S))
  refine R.transpose.{u,v} p hu hU T (W S) (e.inv ≫ E.map (c.app A)) (e'.inv ≫ E.map (c.app A')) z ?_
  intro y
  change (W S).lin (SmoothRep.hom (E.map (c.app A)) (SmoothRep.hom e.inv y)) =
    z • SmoothRep.hom (E.map (c.app A')) (SmoothRep.hom e'.inv ((R.restrict p hu T).lin y))
  rw [hc, hi, map_smul]

end Langlands.Aubert.Twisted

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
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

section
variable [LocallyCompactSpace (RationalPoint k G.X)]
  [NonarchimedeanGroup (RationalPoint k G.X)]

/-- Naturality of the rank transport on maps between two pairs of representations. -/
theorem rationalRankTransport_square (F : rationalFamilyTwist hG i ν hi hν) (t : ℕ)
    {A A' B B' : aubertReps.{u,v} hG} (S : Transport F.θ A A') (V : Transport F.θ B B')
    (f : A ⟶ B) (g : A' ⟶ B') (h : ∀ x, V.lin (SmoothRep.hom f x) = SmoothRep.hom g (S.lin x))
    (y : (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj A) :
    (rationalRankTransport.{u,v} hG i ν hi hν F V t).lin
      (SmoothRep.hom ((rationalAubertRankFunctor.{u,v} hG i ν hi hν t).map f) y) =
    SmoothRep.hom ((rationalAubertRankFunctor.{u,v} hG i ν hi hν t).map g)
      ((rationalRankTransport.{u,v} hG i ν hi hν F S t).lin y) := by
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  exact Transport.onTerminal_square.{u,u,max (u+1) v} (rationalFaceFamily hG i ν hi hν) F
    (Fintype.card (SimpleRoot i ν) - t) S V f g h y

end

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] [T2Space (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "roots" => relativeRootSystem k G hG T i hi
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ
local notation "δP" => standardUnipotent_isUnimodular_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K (closedU K)
local notation "δQ" => (DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ (closedN) :
  IsUnimodularModulus (oppositeUnipotent i ζ) (closedN))

variable (hex : RationalAubertExactStatement.{u,v})
  (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
    repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
    repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation)
  (t : ℕ) (ht : t ≤ K.card)


/-- From duality on opposite induction to standard induction of the dual.
The rank condition here is on the induced object. -/
def rationalRankMate (A : aubertReps.{u,v} hL)
    (hA : (rationalFiniteRank.{u,v} hG i ν hi hν t)
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A)) :
    (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A) ⟶
    (coarseInduction.{u,max (u+1) v} (std K) (closedU K) bK).obj
      ((rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t).obj A) := by
  have := rationalRankFaceMap_isIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht _ hA
  exact directMate (coarseAdjunction.{u,max (u+1) v} (std K) (closedU K) bK (δP))
    (coarseAdjunction.{u,max (u+1) v} (opp) (closedN) bK (δQ))
    (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t) A
    (X := (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A))
    (inv ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht).app
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A)))

variable (H : rationalFaceAction hG i ν hi hν K n hn ζ hζ)

/-- The component transports on opposite induction and standard induction
intertwine the mate up to the determinant on the complementary roots. -/
theorem rationalRankMate_component :
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  ∀ (R : LeviCompatibility (parabolic i ν K) (unipotent i ν K) bK H.outer.θ H.inner.θ)
    (_hθ : Function.Involutive H.outer.θ) {A B : aubertReps.{u,v} hL}
    (hA : (rationalFiniteRank.{u,v} hG i ν hi hν t)
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A))
    (hB : (rationalFiniteRank.{u,v} hG i ν hi hν t)
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj B))
    (S : Transport H.inner.θ A B),
    Transport.SignedSquare
      (rationalRankTransport.{u,v} hG i ν hi hν H.outer
        (H.levi.induce.{u,max (u+1) v} (opp) (closedN) S) t)
      (R.induce.{u,max (u+1) v} (std K) (closedU K)
        (rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner S t))
      (rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht A hA)
      (rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht B hB)
      (rationalExteriorSign hG i ν hi hν K n hn ζ hζ H) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  intro R hθ A B hA hB S
  let z := rationalExteriorSign hG i ν hi hν K n hn ζ hζ H
  have hz : z * z = 1 := by
    dsimp only [z, rationalExteriorSign, orientationSign]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have step := directMate_signedSquare.{u,max (u+1) v} bK (std K) (closedU K) (δP) (opp) (closedN) (δQ)
    (A := A) (A' := B) (θ := H.outer.θ) (σ := H.inner.θ)
    (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t)
    (fun {_ _} V => rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner V t)
    (fun {_ _ _ _} => rationalRankTransport_square.{u,v} hL (iL) ν hiL hνL H.inner t)
    R H.levi (rationalAubertRankFunctor.{u,v} hG i ν hi hν t)
    (rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht)
    (fun {_ _} V => rationalRankTransport.{u,v} hG i ν hi hν H.outer V t) S
    (rationalRankFaceMap_isIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht _ hA)
    (rationalRankFaceMap_isIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht _ hB) z hz
  exact step (fun {_ _} V =>
    rationalRankFaceMap_component.{u,v} hG i ν hi hν K n hn ζ hζ H R hθ V t ht)

end Langlands.Aubert.General.RationalPointFamily
