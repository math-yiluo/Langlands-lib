import Langlands.Representation.Aubert.General.RationalJacquetRank
import Langlands.Representation.Aubert.General.RationalAssociatedOppositeJacquetTransport
import Langlands.Representation.Aubert.General.RationalAssociatedParabolicRestriction
import Langlands.Representation.Aubert.General.RationalRootAssociationLeviTransport
import Langlands.Representation.Aubert.General.RationalSupportAssociationInvariance
import Langlands.Representation.Aubert.General.CanonicalRationalStructure
import Langlands.Representation.Aubert.General.Conjugation

/-! # Opposite Jacquet modules preserve the Aubert rank -/

noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped Classical

universe u v

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

universe uH uK uL uV

/-- Pullback along a composite continuous group equivalence is the iterated
pullback, by the identity linear map. -/
def pullbackTransIso {H : Type uH} {K : Type uK} {L : Type uL} [Group H] [Group K] [Group L]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    (e : H ≃ₜ* K) (f : K ≃ₜ* L) (A : SmoothRep.{0, uL, uV} ℂ L) :
    pullback (e.trans f) A ≅ pullback e (pullback f A) :=
  mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun _ => rfl)

/-- Pullback along a continuous group equivalence preserves irreducibility. -/
theorem isIrreducible_pullback {H : Type uH} {K : Type uK} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] (e : H ≃ₜ* K) {A : SmoothRep.{0, uK, uV} ℂ K}
    (hA : A.IsIrreducible) : (pullback e A).IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff A.representation e).mpr hA

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme Group.RelativeWeylIndexing
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "decL" => isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν

section Conjugation

variable [IsAffineHom G.X.hom]

local instance oppositeJacquetRankTopology : TopologicalSpace (RationalPoint k G.X) :=
  pointTopology

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

section Transport

variable (K K' : Finset (SimpleRoot i ν)) (J : Finset K) (J' : Finset K')
  (g : RationalPoint k G.X)
  (hMg : ∀ x : RationalPoint k G.X, x ∈ levi i ν K' ↔ g⁻¹ * x * g ∈ levi i ν K)
  (hn' : ∀ x : RationalPoint k G.X,
    x ∈ levi i ν (leviIndex K' J') ↔ g⁻¹ * x * g ∈ levi i ν (leviIndex K J))
  (hle : levi i ν (leviIndex K J) ≤ levi i ν K)
  (hle' : levi i ν (leviIndex K' J') ≤ levi i ν K')

omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
  [LocallyCompactSpace (RationalPoint k G.X)] in
include hn' in
/-- Conjugation by `g` matches the sub-Levis `J'` inside `M_{K'}` and `J` inside
`M_K`. -/
theorem conjugation_subgroupOf_levi_mem (x : levi i ν K') :
    x ∈ (levi i ν (leviIndex K' J')).subgroupOf (levi i ν K') ↔
      conjugationEquiv g hMg x ∈ (levi i ν (leviIndex K J)).subgroupOf (levi i ν K) := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, conjugationEquiv_apply]
  exact hn' x

omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
  [LocallyCompactSpace (RationalPoint k G.X)] in
/-- Restricting the conjugation of `M_{K'}` to the sub-Levi of `J'` and then
reading it in `M_{K,J}` is the conjugation of the sub-Levis. -/
theorem conjugation_subgroupEquiv_trans :
    (GroupTransport.subgroupEquiv (conjugationEquiv g hMg)
        (conjugation_subgroupOf_levi_mem i ν K K' J J' g hMg hn')).trans
        (subgroupOfContinuousEquiv hle) =
      (subgroupOfContinuousEquiv hle').trans (conjugationEquiv g hn') := by
  ext y
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    subgroupOfContinuousEquiv_apply, GroupTransport.subgroupEquiv_apply,
    conjugationEquiv_apply, conjugationEquiv_apply, subgroupOfContinuousEquiv_apply]

include hG hi hν in
/-- Conjugation by `g` carries a presentation of `τ` inside `M_K` by a
representation `σ` of the standard sub-Levi `J ⊆ K` to a presentation of the
conjugate of `τ` inside `M_{K'}` by the conjugate of `σ` on the standard
sub-Levi `J' ⊆ K'`, when `g⁻¹ (-) g` carries the standard parabolic, Levi and
unipotent subgroups of `J'` inside `M_{K'}` to those of `J` inside `M_K`. -/
theorem leviInduction_conjugation_subquotient
    (hPP' : ∀ x : levi i ν K', x ∈ (parabolic i ν (leviIndex K' J')).subgroupOf (levi i ν K') ↔
      conjugationEquiv g hMg x ∈ (parabolic i ν (leviIndex K J)).subgroupOf (levi i ν K))
    (hUU' : ∀ x : levi i ν K', x ∈ (unipotent i ν (leviIndex K' J')).subgroupOf (levi i ν K') ↔
      conjugationEquiv g hMg x ∈ (unipotent i ν (leviIndex K J)).subgroupOf (levi i ν K))
    (τ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K))
    (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν (leviIndex K J)))
    (hτσ : SmoothRep.IsSubquotient τ ((leviNormalizedInductionFunctor (closedM K) hle
      (decL K J) (closedU (leviIndex K J))).obj σ)) :
    SmoothRep.IsSubquotient (SmoothRep.pullback (conjugationEquiv g hMg) τ)
      ((leviNormalizedInductionFunctor (closedM K') hle' (decL K' J')
        (closedU (leviIndex K' J'))).obj ((conjugationFunctor g hn').obj σ)) := by
  let := (closedM K).locallyCompactSpace
  let := (closedM K').locallyCompactSpace
  have hMM' := conjugation_subgroupOf_levi_mem i ν K K' J J' g hMg hn'
  let iso2 := GroupTransport.inductionIsoApp (decL K J) (decL K' J') (conjugationEquiv g hMg)
    hPP' hMM' hUU'
    ((closedU (leviIndex K J)).preimage continuous_subtype_val)
    ((closedU (leviIndex K' J')).preimage continuous_subtype_val)
    (SmoothRep.pullback (subgroupOfContinuousEquiv hle) σ)
  let iso3 := (SmoothRep.pullbackTransIso (GroupTransport.subgroupEquiv (conjugationEquiv g hMg)
      hMM') (subgroupOfContinuousEquiv hle) σ).symm ≪≫
    SmoothRep.mkIso (SmoothRep.pullbackEquivOfEq _ _
      (conjugation_subgroupEquiv_trans i ν K K' J J' g hMg hn' hle hle') σ) ≪≫
    SmoothRep.pullbackTransIso (subgroupOfContinuousEquiv hle') (conjugationEquiv g hn') σ
  exact (hτσ.pullback (conjugationEquiv g hMg)).of_iso_right
    (iso2 ≪≫ (normalizedInductionFunctor (decL K' J')
      ((closedU (leviIndex K' J')).preimage continuous_subtype_val)).mapIso iso3)

end Transport

include hG hi hν in
/-- Conjugation by `m`, carrying the opposite parabolic `M_K ⋉ Ū` of `ζ` to the
standard parabolic of `Ks`, carries subquotients of the opposite Jacquet
module to subquotients of the standard Jacquet module along `P_{Ks}`. -/
theorem oppositeJacquet_conjugation_subquotient (K Ks : Finset (SimpleRoot i ν))
    (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)
    (m : RationalPoint k G.X)
    (hMg : ∀ x : RationalPoint k G.X, x ∈ levi i ν Ks ↔ m⁻¹ * x * m ∈ levi i ν K)
    (hUg : ∀ x : RationalPoint k G.X,
      x ∈ unipotent i ν Ks ↔ m⁻¹ * x * m ∈ oppositeUnipotent i ζ)
    (X : SmoothRep.{0, u, max (u + 1) v} ℂ (RationalPoint k G.X))
    (τ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K))
    (hτX : SmoothRep.IsSubquotient τ ((jacquetFunctor.{u, max (u + 1) v}
      (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
      (isClosed_oppositeUnipotent_localField i ζ)).obj X)) :
    SmoothRep.IsSubquotient (SmoothRep.pullback (conjugationEquiv m hMg) τ)
      ((jacquetFunctor.{u, max (u + 1) v} (decP Ks) (closedU Ks)).obj X) :=
  (hτX.pullback (conjugationEquiv m hMg)).of_iso_right
    (jacquetConjugationIsoApp
      (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ) (decP Ks) m
      hMg hUg (isClosed_oppositeUnipotent_localField i ζ) (closedU Ks) X)

variable [Mono i.hom.hom.left]

variable [Fintype (SimpleRoot i ν)] [Fintype (Weyl i)]

omit [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] in
/-- A lift `n` of the longest representative of `K` associates every sub-index
`Js` of the associated subset with its image in `K`. -/
theorem associatedFinset_rootAssociation (K : Finset (SimpleRoot i ν))
    (Js : Finset (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K))
    (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K) :
    rootAssociation i ν normCmp centCmp
      (leviIndex (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) Js)
      (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))
      (n : RationalPoint k G.X) := by
  refine ⟨n.2, ?_⟩
  have h0 := rootSet_associatedFinsetEquiv i ν normCmp centCmp
    (canonicalCoxeterSystem hG i hi ν hν) (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν) K Js
  rw [← hn] at h0
  exact h0

omit [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] in
/-- Conjugation by the inverse of a lift `n` of the longest representative of `K`
carries the standard parabolic and unipotent subgroups of `Js` inside the
associated Levi to those of the image of `Js` inside `M_K`. -/
theorem associatedFinset_restricted_mem (K : Finset (SimpleRoot i ν))
    (Js : Finset (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K))
    (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
    (x : RationalPoint k G.X)
    (hx : (n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹ ∈ levi i ν K) :
    (x ∈ parabolic i ν
        (leviIndex (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) Js) ↔
      (n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹ ∈ parabolic i ν
        (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))) ∧
    (x ∈ unipotent i ν
        (leviIndex (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) Js) ↔
      (n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹ ∈ unipotent i ν
        (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))) := by
  have h := associatedRestrictedParabolic_unipotent_mem i ν normCmp centCmp
    (canonicalCoxeterSystem hG i hi ν hν) (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν)
    (canonicalMinimalityLengthCriterion hG i hi ν hν) (canonicalAssociatedSubsetLaws hG i hi ν hν)
    hG hi hν standardCocharacter K Js n hn ⟨_, hx⟩
  have hback : (n : RationalPoint k G.X)⁻¹ *
      ((n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹) *
        (n : RationalPoint k G.X) = x := by
    group
  dsimp only at h
  rw [hback] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [LocallyCompactSpace (RationalPoint k G.X)] in
/-- The parabolic and unipotent subgroups of `Js` inside the associated Levi,
read in `M_{Ks}`, are carried by conjugation to those of the image of `Js`
inside `M_K`. -/
theorem associatedFinset_conjugation_mem (K : Finset (SimpleRoot i ν))
    (Js : Finset (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K))
    (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
    (hMg : ∀ x : RationalPoint k G.X,
      x ∈ levi i ν (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) ↔
        (n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹ ∈ levi i ν K)
    (x : levi i ν (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K)) :
    (x ∈ (parabolic i ν (leviIndex _ Js)).subgroupOf
        (levi i ν (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K)) ↔
      conjugationEquiv (n : RationalPoint k G.X)⁻¹ hMg x ∈ (parabolic i ν
        (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))).subgroupOf
          (levi i ν K)) ∧
    (x ∈ (unipotent i ν (leviIndex _ Js)).subgroupOf
        (levi i ν (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K)) ↔
      conjugationEquiv (n : RationalPoint k G.X)⁻¹ hMg x ∈ (unipotent i ν
        (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))).subgroupOf
          (levi i ν K)) := by
  have h := associatedFinset_restricted_mem hG i ν hi hν K Js n hn x ((hMg x).mp x.2)
  constructor
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, conjugationEquiv_apply]
    exact h.1
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, conjugationEquiv_apply]
    exact h.2

include hG hi hν in
/-- Conjugation by the inverse of `n` carries an irreducible cuspidal
representation of the sub-Levi of the image of `Js` in `M_K` to an irreducible
cuspidal representation of the sub-Levi of `Js` in the associated Levi. -/
theorem associatedFinset_conjugation_cuspidal (K : Finset (SimpleRoot i ν))
    (Js : Finset (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K))
    (n : Group.RelativeWeyl.normalizer (torusPoints i))
    (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
    (σ : SmoothRep.{0, u, max (u + 1) v} ℂ
      (levi i ν (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))))
    (hσ : σ.IsIrreducible)
    (hc : IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν) closedU
      (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js))
      (closedM _) (decL _) σ) :
    ∃ hn' : ∀ x : RationalPoint k G.X,
        x ∈ levi i ν (leviIndex (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) Js) ↔
          (n : RationalPoint k G.X)⁻¹⁻¹ * x * (n : RationalPoint k G.X)⁻¹ ∈
            levi i ν (leviIndex K (associatedFinsetEquiv (canonicalCoxeterSystem hG i hi ν hν) K Js)),
      ((conjugationFunctor (n : RationalPoint k G.X)⁻¹ hn').obj σ).IsIrreducible ∧
      IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν) closedU
        (leviIndex (associatedSubset (canonicalCoxeterSystem hG i hi ν hν) K) Js) (closedM _)
        (decL _) ((conjugationFunctor (n : RationalPoint k G.X)⁻¹ hn').obj σ) := by
  have hA := associatedFinset_rootAssociation hG i ν hi hν K Js n hn
  have hA' := rootAssociation_inv i ν normCmp centCmp hA
  have hn' := rootAssociation_levi_mem i ν normCmp centCmp hG hi hν standardCocharacter hA'
  refine ⟨hn', SmoothRep.isIrreducible_pullback
    (conjugationEquiv (n : RationalPoint k G.X)⁻¹ hn') hσ, ?_⟩
  exact isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter standardLeviIntersection
    roots normCmp centCmp closedU closedM hn' hA' σ hc

end Conjugation

/-- If `X` has rank `t`, every irreducible subquotient `τ` of the opposite
Jacquet module `r_{P̄} X`, `P̄ = M_K ⋉ Ū` for a standard cocharacter `ζ` of `K`,
that is a subquotient of the induction inside `M_K` of an irreducible cuspidal
representation of the standard sub-Levi with simple roots `J ⊆ K` has
`|J| = t`. -/
theorem rationalAubertRank_oppositeJacquet_series_card (K : Finset (aubertRoots hG i ν))
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ) (t : ℕ)
    (X : aubertReps.{u,v} hG) (hX : rationalAubertRank hG i ν hi hν t X) (J : Finset K) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (τ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K))
      (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν (leviIndex K J))),
      τ.IsIrreducible → σ.IsIrreducible →
      IsLeviCuspidal (parabolic i ν) (levi i ν) (unipotent i ν) closedU (leviIndex K J)
        (closedM _) (decL _) σ →
      SmoothRep.IsSubquotient τ ((leviNormalizedInductionFunctor (closedM K)
        (levi_le_of_subset i ν standardLeviIntersection hG hi hν _ K (leviIndex_subset K J))
        (decL K J) (closedU (leviIndex K J))).obj σ) →
      SmoothRep.IsSubquotient τ ((jacquetFunctor.{u, max (u + 1) v}
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (isClosed_oppositeUnipotent_localField i ζ)).obj X) →
      J.card = t := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := canonicalWeylFintype hG i hi ν hν
  intro τ σ hτ hσ hc hτσ hτX
  let cs := canonicalCoxeterSystem hG i hi ν hν
  have hLength := canonicalRootLengthComparison hG i hi ν hν
  have hSimple := canonicalPositiveSimpleReflectionComparison hG i hi ν hν
  have hMin := canonicalMinimalityLengthCriterion hG i hi ν hν
  have hAssoc := canonicalAssociatedSubsetLaws hG i hi ν hν
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (longestRep cs K)
  have hOpp := associatedOpposite_mem_of_pointRootSigns i ν normCmp centCmp cs hLength hSimple
    hMin hAssoc hG hi hν roots standardCocharacter K n hn ζ hζ
  let Ks := associatedSubset cs K
  let m : RationalPoint k G.X := (n : RationalPoint k G.X)⁻¹
  have hMg (x : RationalPoint k G.X) : x ∈ levi i ν Ks ↔ m⁻¹ * x * m ∈ levi i ν K := by
    simp only [m, inv_inv]
    exact (hOpp x).2.1
  have hUg (x : RationalPoint k G.X) :
      x ∈ unipotent i ν Ks ↔ m⁻¹ * x * m ∈ oppositeUnipotent i ζ := by
    simp only [m, inv_inv]
    exact (hOpp x).2.2
  -- Conjugation carries the opposite Jacquet module to the standard one at `Ks`.
  let c := conjugationEquiv m hMg
  have hτ₁ : (SmoothRep.pullback c τ).IsIrreducible := SmoothRep.isIrreducible_pullback c hτ
  have hτ₁X := oppositeJacquet_conjugation_subquotient hG i ν hi hν K Ks ζ hζ m hMg hUg X τ hτX
  -- The cuspidal datum moves to the associated sub-Levi.
  obtain ⟨Js, rfl⟩ := (associatedFinsetEquiv cs K).surjective J
  obtain ⟨hn', hσ₁, hc₁⟩ := associatedFinset_conjugation_cuspidal hG i ν hi hν K Js n hn σ hσ hc
  have hmem := associatedFinset_conjugation_mem hG i ν hi hν K Js n hn hMg
  have hind := leviInduction_conjugation_subquotient hG i ν hi hν K Ks _ Js m hMg hn'
    (levi_le_of_subset i ν standardLeviIntersection hG hi hν _ K (leviIndex_subset K _))
    (levi_le_of_subset i ν standardLeviIntersection hG hi hν _ Ks (leviIndex_subset Ks Js))
    (fun x => (hmem x).1) (fun x => (hmem x).2) τ σ hτσ
  have hcard := rationalAubertRank_jacquet_series_card hG i ν hi hν Ks t X hX Js _ _ hτ₁ hσ₁
    hc₁ hind hτ₁X
  rw [card_associatedFinsetEquiv]
  exact hcard

/-- The normalized Jacquet module along the opposite parabolic `P̄ = M_K ⋉ Ū` of a
standard cocharacter `ζ` of `K`, of a finite-length representation of rank `t`,
transported to the rational points of the standard Levi scheme of `K`, has
finite length and rank `t` there. -/
theorem rationalOppositeJacquet_rank (K : Finset (aubertRoots hG i ν))
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ) (t : ℕ)
    (X : aubertReps.{u,v} hG) (ht : rationalAubertRank hG i ν hi hν t X) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    haveI := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
    letI : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
      pointTopology
    X.HasFiniteLength →
    let Y := (SmoothRep.pullbackFunctor (leviRationalPointHomeomorph i ν K)).obj
      ((jacquetFunctor.{u, max (u + 1) v}
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (isClosed_oppositeUnipotent_localField i ζ)).obj X)
    Y.HasFiniteLength ∧
      rationalAubertRank (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
        (leviAubertTorus hG i ν K) ν (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) t Y := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  have hM := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  let := hM.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  let : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
    isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
  let : Smooth (Standard.leviScheme i ν (rootSet i ν K)).X.hom := hM.smooth
  let : LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_locallyCompactSpace k _
  let : NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup _
  intro hX Y
  refine ⟨SmoothRep.pullbackFunctor_preservesFiniteLength _ _
    (canonicalOppositeJacquet_preservesFiniteLength hG i ν hi hν K ζ hζ X hX), ?_⟩
  intro τ hτ hτY
  obtain ⟨J', hJ'⟩ := rationalAubertSeries_exists hM (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) τ hτ
  obtain ⟨σ, hσ, hc, hτσ⟩ := leviChart_series hG i ν hi hν K _ _ J' _ _
    (canonicalStandardUnipotent_isClosed hG i ν hi hν) (canonicalStandardLevi_isClosed i ν)
    (isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν) τ hJ'
  have hτ₀ := (isIrreducible_comp_continuousMulEquiv_iff τ.representation
    (leviRationalPointHomeomorph i ν K).symm).mpr hτ
  have hτ₀X := (hτY.pullback (leviRationalPointHomeomorph i ν K).symm).of_iso_right
    (SmoothRep.pullbackSymmIso (leviRationalPointHomeomorph i ν K) _)
  have hcard := rationalAubertRank_oppositeJacquet_series_card hG i ν hi hν K ζ hζ t X ht _ _ σ
    hτ₀ hσ hc hτσ hτ₀X
  exact ⟨J', by rw [← hcard, Finset.card_map], hJ'⟩

end Langlands.Aubert.General.RationalPointFamily
