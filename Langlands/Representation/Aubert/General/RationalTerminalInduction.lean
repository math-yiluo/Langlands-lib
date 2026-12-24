import Langlands.Representation.Aubert.General.RationalHomologyRank
import Langlands.Representation.Aubert.General.RationalJacquetRank
import Langlands.Representation.Aubert.General.RationalFirstAdjointness
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction

/-! # Opposite induction on the terminal quotients at a prescribed homology degree -/

noncomputable section
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

open SmoothRep

/-- After any change of Levi group, the inducing representation is a quotient
of the Jacquet module of the induced representation. -/
theorem inducing_quotient_jacquet_induction {H L : Type u} [Group H] [Group L]
    [TopologicalSpace H] [TopologicalSpace L] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {P M U : Subgroup H} (h : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set H))
    (hδ : IsUnimodularModulus U hc) (hp : Continuous h.projection) (e : L ≃ₜ* M)
    (σ : SmoothRep.{0,u,max u v} ℂ M) :
    IsQuotient ((pullbackFunctor e).obj σ) ((pullbackFunctor e).obj
      ((jacquetFunctor h hc).obj ((normalizedInductionFunctor h hc).obj σ))) := by
  let X := (normalizedInductionFunctor h hc).obj σ
  let Y := (jacquetFunctor h hc).obj X
  let f : Y.representation.IntertwiningMap σ.representation :=
    General.FirstAdjointness.equiv h hc hδ X σ (Representation.IntertwiningMap.id X.representation)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := normalizedInduction_eval_surjective h hc hp σ x
    exact ⟨Jacquet.Localization.mk X.representation U 1 a,ha⟩
  exact ⟨(pullbackFunctor e).map (ofHom f),hf⟩

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)


local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- The terminal quotient in the degree determined by rank, as a value of
the rational Aubert functor. -/
def terminalIsoAubertOfRank [LinearOrder (aubertRoots hG i ν)] (X : aubertReps.{u,v} hG)
    (t m : ℕ) (h : rationalAubertRank hG i ν hi hν t X)
    (hm : Nat.card (aubertRoots hG i ν) - t = m) :
    canonicalRationalTerminalObject.{u,v} hG i ν hi hν X m ≅
      (rationalAubertFunctor.{u,v} hG i ν hi hν).obj X := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  rw [← hm, Nat.card_eq_fintype_card]
  exact ((rationalAubertRankIso.{u,v} hG i ν hi hν t).app ⟨X,h⟩).symm

variable (K : Finset (aubertRoots hG i ν))
local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => leviAubertTorus hG i ν K
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K
local notation "eL" => leviRationalPointHomeomorph i ν K

/-- The inducing representation has the same rank as its normalized induction,
after pullback to the rational points of the standard Levi scheme. -/
theorem rationalInducingRank (t : ℕ) :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  haveI := (hL).isAffineHom
  letI : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) := pointTopology
  ∀ (σ : SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K)), σ.HasFiniteLength →
    rationalAubertRank hG i ν hi hν t ((canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj σ) →
    rationalAubertRank hL iL ν hiL hνL t ((pullbackFunctor eL).obj σ) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := (hL).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  intro σ hσ ht
  let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj σ
  have hX := canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K σ hσ
  have hy := (rationalStandardJacquet_rank.{u,v} hG i ν hi hν K t X ht hX).2
  have hs := inducing_quotient_jacquet_induction.{u,max (u+1) v} (decP K) (closedU K)
    (standardUnipotent_isUnimodular_of_standardCocharacterStatement
      i ν standardCocharacter hG hi hν K (closedU K))
    (continuous_standard_projection i ν standardCocharacter hG hi hν K) eL σ
  intro π hπ hp
  exact hy π hπ (smoothSubquotientTransitivity ℂ _ _ _ _ hp hs.isSubquotient)

variable [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
  (leviAubertTorus hG i ν K) ν)]

/-- Terminal quotient on the Levi scheme pulled back to the Levi subgroup. -/
abbrev rationalLeviTerminalObject :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K) → ℕ →
    SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K) := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let := (hL).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  exact fun σ m => (pullbackFunctor (eL).symm).obj
    (canonicalRationalTerminalObject.{u,v} hL iL ν hiL hνL ((pullbackFunctor eL).obj σ) m)

/-- At complementary degrees for the same rank, homology concentration of
the induced object suffices to compare the two terminal quotients. -/
def rationalTerminalInduction [LinearOrder (aubertRoots hG i ν)]
    (hex : RationalAubertExactStatement.{u,v}) (hop : RationalAubertOppositeInductionStatement.{u,v})
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ)
    (d l t : ℕ) (hd : Nat.card (aubertRoots hG i ν) - t = d)
    (ht : Nat.card (aubertRoots hG i ν) - d = t)
    (hl : Nat.card (aubertRoots hL iL ν) - t = l) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    ∀ (σ : SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K)), σ.HasFiniteLength →
      RationalHomologyConcentratedAt hG i ν hi hν
        ((canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj σ) d →
      (canonicalRationalTerminalObject.{u,v} hG i ν hi hν
          ((canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj σ) d ≅
        (canonicalOppositeInductionFunctor.{u,max (u+1) v} hG i ν hi hν K ζ hζ).obj
          (rationalLeviTerminalObject.{u,v} hG i ν hi hν K σ l)) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := (hL).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  intro σ hσ hx
  let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj σ
  have hX := canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K σ hσ
  have hr : rationalAubertRank hG i ν hi hν t X := by
    rw [← ht]
    exact rationalAubertRank_of_homology hG i ν hi hν hex X d hx hX
  have hs := rationalInducingRank.{u,v} hG i ν hi hν K t σ hσ hr
  let a := terminalIsoAubertOfRank hG i ν hi hν X t d hr hd
  let b := terminalIsoAubertOfRank hL iL ν hiL hνL _ t l hs hl
  let c := (hop k G hG T i ν hi hν K ζ hζ).some.app ⟨σ,hσ⟩
  let F := canonicalOppositeInductionFunctor.{u,max (u+1) v} hG i ν hi hν K ζ hζ
  exact a ≪≫ c ≪≫ F.mapIso ((pullbackFunctor (eL).symm).mapIso b.symm)

end Langlands.Aubert.General.RationalPointFamily
