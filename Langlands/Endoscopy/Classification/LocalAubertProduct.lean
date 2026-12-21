import Langlands.Endoscopy.Classification.LocalAubertSupport
import Langlands.Representation.Plancherel.NormalizedProductInduction
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Product coordinates for a cuspidal presentation inside a standard Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Langlands.Endoscopy.Classification.LocalGroup.RationalChart
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
open Plancherel MixedProductTensor
universe a g r b c

theorem external_subquotient {G : Type b} {H : Type c} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    {A A' : SmoothRep.{0,b,r} ℂ G} {B B' : SmoothRep.{0,c,r} ℂ H}
    (hA : IsSubquotient A A') (hB : IsSubquotient B B') :
    IsSubquotient (externalObj (A,B)) (externalObj (A',B')) := by
  obtain ⟨C,i,p,hi,hp⟩ := isSubquotient_iff_exists.mp hA
  obtain ⟨D,j,q,hj,hq⟩ := isSubquotient_iff_exists.mp hB
  refine isSubquotient_iff_exists.mpr ⟨externalObj (C,D),
    SmoothRep.ofHom (externalMap (hom i) (hom j)),
    SmoothRep.ofHom (externalMap (hom p) (hom q)), ?_, ?_⟩
  · exact TensorProduct.map_injective_of_flat_flat (hom i).toLinearMap (hom j).toLinearMap hi hj
  · exact TensorProduct.map_surjective (g := (hom p).toLinearMap) (g' := (hom q).toLinearMap) hp hq

variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : RationalChart k)
    {G H : Type a} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Product coordinates within `K`, including the three subgroup comparisons
for the inner parabolic at `J`. -/
structure LeviProduct (K : Finset D.Roots) (J : Finset K)
    (P M U : Subgroup G) (Q N V : Subgroup H) where
  equiv : levi D.i D.ν K ≃ₜ* G × H
  par : ∀ x, x ∈ (parabolic D.i D.ν (leviIndex K J)).subgroupOf (levi D.i D.ν K) ↔
    equiv x ∈ P.prod Q
  lev : ∀ x, x ∈ (levi D.i D.ν (leviIndex K J)).subgroupOf (levi D.i D.ν K) ↔
    equiv x ∈ M.prod N
  rad : ∀ x, x ∈ (unipotent D.i D.ν (leviIndex K J)).subgroupOf (levi D.i D.ν K) ↔
    equiv x ∈ U.prod V

namespace LeviProduct
variable {D} {K : Finset D.Roots} {J : Finset K}
    {P M U : Subgroup G} {Q N V : Subgroup H}
    (F : D.LeviProduct K J P M U Q N V)

local notation "closedU" => canonicalStandardUnipotent_isClosed D.reductive D.i D.ν
  D.maximal D.generic
local notation "closedM" => canonicalStandardLevi_isClosed D.i D.ν
local notation "innerDec" => isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection
  D.reductive D.maximal D.generic
local notation "incl" => levi_le_of_subset D.i D.ν standardLeviIntersection
  D.reductive D.maximal D.generic _ K (leviIndex_subset K J)

/-- The product on the smaller standard Levi, transported via the actual
subgroup inside `K`. -/
def datum (A : SmoothRep.{0,a,max (a+1) r} ℂ M) (B : SmoothRep.{0,a,max (a+1) r} ℂ N) :
    SmoothRep.{0,a,max (a+1) r} ℂ (levi D.i D.ν (leviIndex K J)) :=
  SmoothRep.pullback (subgroupOfContinuousEquiv incl).symm
    (SmoothRep.pullback (GroupTransport.subgroupEquiv F.equiv F.lev) (productLeviObject A B))

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
theorem datum_irreducible (A : SmoothRep.{0,a,max (a+1) r} ℂ M)
    (B : SmoothRep.{0,a,max (a+1) r} ℂ N) (ha : IsAdmissible A.representation)
    (hA : A.IsIrreducible) (hB : B.IsIrreducible) : (F.datum A B).IsIrreducible := by
  have hs := fun f => (admissibleSchur_scalarEndomorphism A.representation ha hA f).exists
  have hi := TwoFactorExternalTensor.irreducible A.representation B.representation hs
  have hp : (productLeviObject A B).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff (binaryExternalObject A B).representation
      (HaarModulus.subgroupProdEquiv M N)).mpr hi
  have ht := (isIrreducible_comp_continuousMulEquiv_iff (productLeviObject A B).representation
    (GroupTransport.subgroupEquiv F.equiv F.lev)).mpr hp
  exact (isIrreducible_comp_continuousMulEquiv_iff _
    (subgroupOfContinuousEquiv incl).symm).mpr ht

variable [LocallyCompactSpace G] [LocallyCompactSpace H]
    [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [CompactSpace (Induction.LeftQuotient P)] [CompactSpace (Induction.LeftQuotient Q)]
    (d : IsSemidirectDecomposition P M U) (f : IsSemidirectDecomposition Q N V)
    (hu : IsClosed (U : Set G)) (hv : IsClosed (V : Set H))
    (A : SmoothRep.{0,a,max (a+1) r} ℂ M) (B : SmoothRep.{0,a,max (a+1) r} ℂ N)

private def binaryInducedIso :
    externalObj ((normalizedInductionFunctor d hu).obj A,
      (normalizedInductionFunctor f hv).obj B) ≅
    (normalizedInductionFunctor (d.prod f) (hu.prod hv)).obj (productLeviObject A B) :=
  SmoothRep.mkIso (normalizedProductInductionTensorEquiv d f hu hv A B)

private def subgroupInductionIso {Z : Type a} [Group Z] [TopologicalSpace Z]
    [LocallyCompactSpace Z] [NonarchimedeanGroup Z]
    {S R T W : Subgroup Z}
    (hS : IsClosed (S : Set Z)) (hTS : T ≤ S)
    (h : IsSemidirectDecomposition (R.subgroupOf S) (T.subgroupOf S) (W.subgroupOf S))
    (hW : IsClosed (W : Set Z))
    (τ : SmoothRep.{0,a,max (a+1) r} ℂ (T.subgroupOf S)) :
    letI := hS.locallyCompactSpace
    (normalizedInductionFunctor h (hW.preimage continuous_subtype_val)).obj τ ≅
    (leviNormalizedInductionFunctor hS hTS h hW).obj
      (SmoothRep.pullback (subgroupOfContinuousEquiv hTS).symm τ) := by
  let := hS.locallyCompactSpace
  exact (normalizedInductionFunctor h (hW.preimage continuous_subtype_val)).mapIso
    (SmoothRep.pullbackSymmIso (subgroupOfContinuousEquiv hTS).symm τ).symm

private def innerIso (ρ : SmoothRep.{0,a,max (a+1) r} ℂ (M.prod N)) :
    (SmoothRep.pullbackFunctor F.equiv).obj
        ((normalizedInductionFunctor (d.prod f) (hu.prod hv)).obj ρ) ≅
    (leviNormalizedInductionFunctor (closedM K) incl (innerDec K J)
      (closedU (leviIndex K J))).obj
        (SmoothRep.pullback (subgroupOfContinuousEquiv incl).symm
          (SmoothRep.pullback (GroupTransport.subgroupEquiv F.equiv F.lev) ρ)) := by
  let := (closedM K).locallyCompactSpace
  let τ := SmoothRep.pullback (GroupTransport.subgroupEquiv F.equiv F.lev) ρ
  let hclosed := (closedU (leviIndex K J)).preimage
    (continuous_subtype_val (p := fun x => x ∈ levi D.i D.ν K))
  exact GroupTransport.inductionIsoApp (d.prod f) (innerDec K J) F.equiv F.par F.lev F.rad
      (hu.prod hv) hclosed ρ ≪≫
    subgroupInductionIso (closedM K) incl (innerDec K J) (closedU (leviIndex K J)) τ

/-- Compare the product of normalized inductions with inner induction in the
ambient standard family. -/
def inducedIso :
    SmoothRep.pullback F.equiv (externalObj
      ((normalizedInductionFunctor d hu).obj A, (normalizedInductionFunctor f hv).obj B)) ≅
    (leviNormalizedInductionFunctor (closedM K) incl (innerDec K J)
      (closedU (leviIndex K J))).obj (F.datum A B) :=
  (SmoothRep.pullbackFunctor F.equiv).mapIso (binaryInducedIso d f hu hv A B) ≪≫
    F.innerIso d f hu hv (productLeviObject A B)

theorem series {X : SmoothRep.{0,a,max (a+1) r} ℂ G}
    {Y : SmoothRep.{0,a,max (a+1) r} ℂ H}
    (hX : IsSubquotient X ((normalizedInductionFunctor d hu).obj A))
    (hY : IsSubquotient Y ((normalizedInductionFunctor f hv).obj B))
    (hi : (F.datum A B).IsIrreducible)
    (hc : IsLeviCuspidal (parabolic D.i D.ν) (levi D.i D.ν) (unipotent D.i D.ν)
      closedU (leviIndex K J) (closedM _) (innerDec _) (F.datum A B)) :
    D.LeviSeries K J (SmoothRep.pullback F.equiv (externalObj (X,Y))) :=
  ⟨F.datum A B, hi, hc, ((external_subquotient hX hY).pullback F.equiv).of_iso_right
    (F.inducedIso d f hu hv A B)⟩

end LeviProduct

variable (E : RationalChart k)
local notation "decD" => isSemidirectDecomposition_of_standardCocharacterStatement
  D.i D.ν standardCocharacter D.reductive D.maximal D.generic
local notation "hUD" => canonicalStandardUnipotent_isClosed D.reductive D.i D.ν
  D.maximal D.generic
local notation "cuspD" => IsLeviCuspidal (parabolic D.i D.ν) (levi D.i D.ν)
  (unipotent D.i D.ν) (hUD)

local notation "decE" => isSemidirectDecomposition_of_standardCocharacterStatement
  E.i E.ν standardCocharacter E.reductive E.maximal E.generic
local notation "hUE" => canonicalStandardUnipotent_isClosed E.reductive E.i E.ν
  E.maximal E.generic
local notation "cuspE" => IsLeviCuspidal (parabolic E.i E.ν) (levi E.i E.ν)
  (unipotent E.i E.ν) (hUE)


/-- One comparison covers either direction of occurrence at the outer Levi.
The left factor has an induction presentation and the right one is the
pullback of a packet representative in a specified cuspidal series. -/
theorem product_rank_drop {L : LocalGroup.{g}} {R : LocalGroup.{b}}
    (e : D.X ≃ₜ* L.X) (e' : E.X ≃ₜ* R.X)
    (hc : ∀ x, x ∈ L.identity) (hc' : ∀ x, x ∈ R.identity)
    (π : L.Irr.{g,max (a+1) r}) (σ : R.Irr.{b,max (a+1) r})
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    {P M U : Subgroup G} [CompactSpace (Induction.LeftQuotient P)]
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
    (A : SmoothRep.{0,a,max (a+1) r} ℂ M) (ha : IsAdmissible A.representation)
    (hA : A.IsIrreducible) (X : SmoothRep.{0,a,max (a+1) r} ℂ G)
    (hX : IsSubquotient X ((normalizedInductionFunctor d hu).obj A))
    {K : Finset D.Roots} {J : Finset K} {I : Finset E.Roots}
    (hs : E.PointSeries e' I σ)
    (F : D.LeviProduct K J P M U (parabolic E.i E.ν I) (levi E.i E.ν I)
      (unipotent E.i E.ν I))
    (ht : ∀ B : SmoothRep.{0,a,max (a+1) r} ℂ (levi E.i E.ν I), B.IsIrreducible →
      cuspE I (canonicalStandardLevi_isClosed E.i E.ν I)
        (isSemidirectDecomposition_in_levi E.i E.ν standardLeviIntersection
          E.reductive E.maximal E.generic I) B →
      cuspD (leviIndex K J) (canonicalStandardLevi_isClosed D.i D.ν _)
        (isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection
          D.reductive D.maximal D.generic _) (F.datum A B))
    {n : ℕ} (geo : LeviRestriction (D.standardLevi (leviIndex K J)) (E.standardLevi I) n)
    (h : let Y := SmoothRep.pullback e' (R.model σ)
         let Z := SmoothRep.pullback e (L.model π)
         IsSubquotient Z ((normalizedInductionFunctor (decD K) (hUD K)).obj
           (SmoothRep.pullback F.equiv (externalObj (X,Y)))) ∨
         (Nontrivial X ∧ IsSubquotient (externalObj (X,Y))
           (SmoothRep.pullback F.equiv.symm ((jacquetFunctor (decD K) (hUD K)).obj Z)))) :
    (D.atGroup e hc).rank π = n + (E.atGroup e' hc').rank σ := by
  rw [E.atGroup_rank_of_series e' hc' σ hs, ← geo.rank_eq (D.standardLevi_reductive _)]
  have := compactSpace_leftQuotient_parabolic E.i E.ν BruhatTits.dynamicParabolicQuotientCompact
    standardCocharacter E.reductive E.maximal E.generic I
  obtain ⟨hY, B, hB, hcB, hσ⟩ := hs
  have hp := F.series d (decE I) hu (hUE I) A B hX hσ
    (F.datum_irreducible A B ha hA hB) (ht B hB hcB)
  rcases h with hi | ⟨hn, hj⟩
  · exact D.rank_induction e hc π hp hi
  · let Y := SmoothRep.pullback e' (R.model σ)
    have : Nontrivial Y := IsSimpleModule.nontrivial (MonoidAlgebra ℂ E.X) Y.representation.asModule
    have : Nontrivial (SmoothRep.pullback F.equiv (externalObj (X,Y))) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      exact ⟨x ⊗ₜ[ℂ] y, 0, TensorMultiplicity.tmul_ne_zero hx hy⟩
    exact D.rank_jacquet e hc π hp (subquotient_pullback_right_iff F.equiv.symm |>.mp hj)

end Langlands.Endoscopy.Classification.LocalGroup.RationalChart
