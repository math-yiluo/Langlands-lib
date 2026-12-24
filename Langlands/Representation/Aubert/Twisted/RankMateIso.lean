import Langlands.Representation.Aubert.Twisted.RankMate
import Langlands.Representation.Aubert.Twisted.RankEquivalence
import Langlands.Representation.Aubert.General.RationalOppositeJacquetRank

/-! # Invertibility of the signed comparison on opposite induction -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
universe u v
open CategoryTheory AlgebraicGeometry Finset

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

private theorem hom_zero_of_adjunction {C M : Type*} [Category* C] [Category* M]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms M] {R : C ⥤ M} {I : M ⥤ C}
    (p : R ⊣ I) (Y : C) (A : M) (h : ∀ f : R.obj Y ⟶ A, f = 0) (g : Y ⟶ I.obj A) : g = 0 :=
  (p.homEquiv Y A).symm.injective ((h _).trans (h _).symm)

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
local notation "δP" => standardUnipotent_isUnimodular_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K (closedU K)
local notation "δQ" => (DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ (closedN) :
  IsUnimodularModulus (oppositeUnipotent i ζ) (closedN))

/-- Standard induction in Levi coordinates preserves the rank condition on
finite-length representations. -/
theorem rationalStandardInduction_finiteRank (t : ℕ) (A : aubertReps.{u,v} hL)
    (ha : rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t A) :
    rationalFiniteRank.{u,v} hG i ν hi hν t
      ((coarseInduction.{u,max (u+1) v} (std K) (closedU K) bK).obj A) := by
  have hf := canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K _
    (pullbackFunctor_preservesFiniteLength (bK).symm A ha.1)
  refine rationalFiniteRank_of_hom_zero.{u,v} hG i ν hi hν t _ hf ?_
  intro r hr Y hy
  refine hom_zero_of_adjunction (coarseAdjunction.{u,max (u+1) v} (std K) (closedU K) bK (δP)) Y A ?_
  have h := rationalStandardJacquet_rank.{u,v} hG i ν hi hν K r Y hy.2 hy.1
  exact rationalAubertRank_hom_zero.{u,v} hL (iL) ν hiL hνL hr h.2 ha.2

/-- Opposite induction in Levi coordinates preserves the rank condition on
finite-length representations. -/
theorem rationalOppositeInduction_finiteRank (t : ℕ) (A : aubertReps.{u,v} hL)
    (ha : rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t A) :
    rationalFiniteRank.{u,v} hG i ν hi hν t
      ((coarseInduction.{u,max (u+1) v} (opp) (closedN) bK).obj A) := by
  have hf := canonicalOppositeInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K ζ hζ _
    (pullbackFunctor_preservesFiniteLength (bK).symm A ha.1)
  refine rationalFiniteRank_of_hom_zero.{u,v} hG i ν hi hν t _ hf ?_
  intro r hr Y hy
  refine hom_zero_of_adjunction (coarseAdjunction.{u,max (u+1) v} (opp) (closedN) bK (δQ)) Y A ?_
  have h := rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K ζ hζ r Y hy.2 hy.1
  exact rationalAubertRank_hom_zero.{u,v} hL (iL) ν hiL hνL hr h.2 ha.2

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

/-- The natural isomorphism with the Frobenius mate as forward map. -/
def rationalRankInductionIso :
    (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).ι ⋙
      coarseInduction.{u,max (u+1) v} (opp) (closedN) bK ⋙ rationalAubertRankFunctor.{u,v} hG i ν hi hν t ≅
    (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).ι ⋙
      rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t ⋙
      coarseInduction.{u,max (u+1) v} (std K) (closedU K) bK := by
  have hd := rationalRankAction_isEquivalence.{u,v} hG i ν hi hν hex t
  have he := rationalRankAction_isEquivalence.{u,v} hL (iL) ν hiL hνL hex t
  exact @directInductionIso _ _ _ _ _ _ _ _
    (coarseAdjunction.{u,max (u+1) v} (std K) (closedU K) bK (δP))
    (coarseAdjunction.{u,max (u+1) v} (opp) (closedN) bK (δQ))
    (rationalAubertRankFunctor.{u,v} hG i ν hi hν t)
    (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t)
    (rationalFiniteRank.{u,v} hG i ν hi hν t) (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t)
    (rationalRankFunctor_finiteRank.{u,v} hG i ν hi hν t)
    (rationalRankFunctor_finiteRank.{u,v} hL (iL) ν hiL hνL t)
    (fun X hX => rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K ζ hζ t X hX.2 hX.1)
    (rationalOppositeInduction_finiteRank.{u,v} hG i ν hi hν K ζ hζ t)
    (rationalStandardInduction_finiteRank.{u,v} hG i ν hi hν K t)
    (rationalRankFaceIso.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht)
    hd he.full he.faithful

theorem rationalRankInductionIso_hom
    (A : (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).FullSubcategory) :
    (rationalRankInductionIso.{u,v} hG i ν hi hν K ζ hζ n hn hex hs t ht).hom.app A =
      rationalRankMate.{u,v} hG i ν hi hν K n hn ζ hζ hex hs t ht A.obj
        (rationalOppositeInduction_finiteRank.{u,v} hG i ν hi hν K ζ hζ t A.obj A.property) := rfl

end
end Langlands.Aubert.General.RationalPointFamily
