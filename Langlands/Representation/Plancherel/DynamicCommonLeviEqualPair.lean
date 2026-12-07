import Langlands.Representation.Plancherel.DynamicCommonLeviStructuralComparison
import Langlands.Representation.Plancherel.ActualCommonLeviReindexedOperators

/-! # Compact standard operators on equal ordered pairs of rational parabolics -/

noncomputable section

set_option maxRecDepth 4096
set_option hygiene false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviCompact

open Aubert.General Induction StandardIntertwining QuotientIntegration Langlands.Haar
open StandardIntertwining.OrderedSubgroupFactorization
open DynamicCommonLeviComposition DynamicOppositeStandardIntertwining
open DynamicCommonLeviStructuralComparison

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
local notation "H" => rationalPoints G

variable (χ : Cochar) (K : OpenSubgroup H) (hK : IsCompact (K : Set H))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Cover" U => ∀ v : U, ∃ C : OpenSubgroup U, IsCompact (C : Set U) ∧ v ∈ C

private theorem compactCover (x : Cochar) : Cover (radical x) := by
  intro v
  obtain ⟨D, hD, hv⟩ := Langlands.BruhatTits.DynamicUnipotentContainment.exists_compactOpenSubgroup
    x {v} isCompact_singleton
  exact ⟨D, hD, hv (Set.mem_singleton v)⟩

section Literal

local instance subgroupMeasurable {L : Type u} [Group L] [TopologicalSpace L]
    (U : Subgroup L) : MeasurableSpace U := borel _
local instance subgroupBorel {L : Type u} [Group L] [TopologicalSpace L]
    (U : Subgroup L) : BorelSpace U := ⟨rfl⟩
local instance equalPairQuotientMeasurable {L : Type u} [Group L] [TopologicalSpace L]
    (U V : Subgroup L) : MeasurableSpace (QuotientSpace (U := U) V) := borel _
local instance equalPairQuotientBorel {L : Type u} [Group L] [TopologicalSpace L]
    (U V : Subgroup L) : BorelSpace (QuotientSpace (U := U) V) := ⟨rfl⟩

variable {P Q U V : Subgroup H}
  (d₀ : IsSemidirectDecomposition P (levi χ) U)
  (d₁ : IsSemidirectDecomposition Q (levi χ) V)
  (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H))
  (cU : Cover U) (cV : Cover V)

local notation "μ" => subgroupCompactOpenHaar K hK V hV
local notation "ι" => sourceIntersectionHaar K hK U V hU hV
local notation "q" => sourceQuotientMeasure K hK U V hU hV cU cV

private abbrev literalFullDomain : Set X :=
  standardIntertwiningFullDomainRegion d₀ hU V (parameterHomeomorph χ)
    (normCharacters χ) q A

variable
  (hδ₀ : IsUnimodularModulus U hU) (hδ₁ : IsUnimodularModulus V hV)
  (hP : IsClosed (P : Set H)) (hQ : IsClosed (Q : Set H))
  (hPK : ∀ g : H, ∃ p : P, ∃ k : K, g = (p : H) * (k : H))
  (hQK : ∀ g : H, ∃ p : Q, ∃ k : K, g = (p : H) * (k : H))
  (hr₀ : Continuous d₀.projection) (hr₁ : Continuous d₁.projection)
  (hsq : SquaredModulusCompatibility d₀ hU d₁ hV)

private abbrev literalCompactOperator
    (z : literalFullDomain χ K hK A d₀ hU hV cU cV) :
    CompactInductionPicture d₀ K A →ₗ[ℂ] CompactInductionPicture d₁ K A := by
  letI : IsMulRightInvariant μ := sourceSubgroupHaar_rightInvariant_of_cover K hK V hV cV
  letI : IsMulRightInvariant ι := sourceIntersectionHaar_rightInvariant_of_cover K hK U V hU hV cU
  exact standardCompactOperator d₀ hU hδ₀ K hP hK hPK (leviNormCharacters χ)
    (fun b => (DynamicOppositeCanonicalScalar.normCharacters_continuous χ b).comp
      (parameterHomeomorph χ).symm.continuous) hr₀ d₁ hV hδ₁ hQ hQK hr₁ q μ ι
    (sourceQuotientMeasure_isCompatible K hK U V hU hV cU cV)
    (levi_isClosed χ) hsq (parameterTransport χ z.val) A z.property

private theorem literalFullDomain_congr {P' U' V' : Subgroup H}
    (eP : P = P') (eU : U = U') (eV : V = V')
    (d₀' : IsSemidirectDecomposition P' (levi χ) U')
    (hU' : IsClosed (U' : Set H)) (hV' : IsClosed (V' : Set H))
    (cU' : Cover U') (cV' : Cover V') :
    literalFullDomain χ K hK A d₀ hU hV cU cV =
      literalFullDomain χ K hK A d₀' hU' hV' cU' cV' := by
  subst P' U' V'
  rfl

/-- Compact restrictions for presentations of the same rational parabolic and radical
are related by the identity on the underlying functions. -/
abbrev compactPictureEqualPair {P' U' : Subgroup H}
    (eP : P = P') (eU : U = U') (d₀' : IsSemidirectDecomposition P' (levi χ) U') :
    CompactInductionPicture d₀ K A ≃ₗ[ℂ] CompactInductionPicture d₀' K A :=
  (compactPictureComparisonOfEq eP rfl eU d₀ d₀' K A).toLinearEquiv

theorem compactPictureEqualPair_eval {P' U' : Subgroup H}
    (eP : P = P') (eU : U = U') (d₀' : IsSemidirectDecomposition P' (levi χ) U')
    (v : CompactInductionPicture d₀ K A) (k : K) :
    eval _ _ (compactPictureEqualPair χ K A d₀ eP eU d₀' v) k = eval _ _ v k :=
  compactPictureComparisonOfEq_eval eP rfl eU d₀ d₀' K A v k

set_option maxHeartbeats 1500000 in
private theorem literalCompactOperator_congr {P' Q' U' V' : Subgroup H}
    (eP : P = P') (eQ : Q = Q') (eU : U = U') (eV : V = V')
    (d₀' : IsSemidirectDecomposition P' (levi χ) U')
    (d₁' : IsSemidirectDecomposition Q' (levi χ) V')
    (hU' : IsClosed (U' : Set H)) (hV' : IsClosed (V' : Set H))
    (cU' : Cover U') (cV' : Cover V')
    (hδ₀' : IsUnimodularModulus U' hU') (hδ₁' : IsUnimodularModulus V' hV')
    (hP' : IsClosed (P' : Set H)) (hQ' : IsClosed (Q' : Set H))
    (hP'K : ∀ g : H, ∃ p : P', ∃ k : K, g = (p : H) * (k : H))
    (hQ'K : ∀ g : H, ∃ p : Q', ∃ k : K, g = (p : H) * (k : H))
    (hr₀' : Continuous d₀'.projection) (hr₁' : Continuous d₁'.projection)
    (hsq' : SquaredModulusCompatibility d₀' hU' d₁' hV')
    (z : X) (hz : z ∈ literalFullDomain χ K hK A d₀ hU hV cU cV)
    (hz' : z ∈ literalFullDomain χ K hK A d₀' hU' hV' cU' cV') :
    let e₀ := compactPictureEqualPair χ K A d₀ eP eU d₀'
    let e₁ := compactPictureEqualPair χ K A d₁ eQ eV d₁'
    (literalCompactOperator χ K hK A d₀' d₁' hU' hV' cU' cV'
      hδ₀' hδ₁' hP' hQ' hP'K hQ'K hr₀' hr₁' hsq' ⟨z, hz'⟩).comp e₀.toLinearMap =
      e₁.toLinearMap.comp (literalCompactOperator χ K hK A d₀ d₁ hU hV cU cV
        hδ₀ hδ₁ hP hQ hPK hQK hr₀ hr₁ hsq ⟨z, hz⟩) := by
  subst P' Q' U' V'
  rfl

end Literal

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable (x y x' y' : Cochar)
  (hx : Dynamic.centralizer x = Dynamic.centralizer χ)
  (hy : Dynamic.centralizer y = Dynamic.centralizer χ)
  (hx' : Dynamic.centralizer x' = Dynamic.centralizer χ)
  (hy' : Dynamic.centralizer y' = Dynamic.centralizer χ)
  (ex : parabolic x = parabolic x') (ey : parabolic y = parabolic y')
  (eu : radical x = radical x') (ev : radical y = radical y')

local notation "d₀" => commonDecomposition χ x hx
local notation "d₁" => commonDecomposition χ y hy
local notation "d₀'" => commonDecomposition χ x' hx'
local notation "d₁'" => commonDecomposition χ y' hy'

include ex eu ev in
/-- Full convergence on the common parameter space depends only on the ordered
rational subgroups and the source Haar normalization. -/
theorem pairFullDomainRegion_equalPair :
    pairFullDomainRegion χ K hK x hx y A = pairFullDomainRegion χ K hK x' hx' y' A :=
  literalFullDomain_congr χ K hK A d₀ (radical_isClosed x) (radical_isClosed y)
    (compactCover x) (compactCover y) ex eu ev d₀'
    (radical_isClosed x') (radical_isClosed y') (compactCover x') (compactCover y')

variable (hG : IsConnectedReductive G)
  (hxK : ∀ g : H, ∃ p : parabolic x, ∃ k : K, g = (p : H) * (k : H))
  (hyK : ∀ g : H, ∃ p : parabolic y, ∃ k : K, g = (p : H) * (k : H))
  (hx'K : ∀ g : H, ∃ p : parabolic x', ∃ k : K, g = (p : H) * (k : H))
  (hy'K : ∀ g : H, ∃ p : parabolic y', ∃ k : K, g = (p : H) * (k : H))
  (hsq : SquaredModulusCompatibility d₀ (radical_isClosed x) d₁ (radical_isClosed y))
  (hsq' : SquaredModulusCompatibility d₀' (radical_isClosed x') d₁' (radical_isClosed y'))

set_option maxHeartbeats 1700000 in
/-- The two compact standard operators commute with the identity maps on
compact sections when both ordered rational parabolic and radical subgroups agree. -/
theorem compactFamily_equalPair
    (z : X) (hz : z ∈ pairFullDomainRegion χ K hK x hx y A)
    (hz' : z ∈ pairFullDomainRegion χ K hK x' hx' y' A) :
    let e₀ := compactPictureEqualPair χ K A d₀ ex eu d₀'
    let e₁ := compactPictureEqualPair χ K A d₁ ey ev d₁'
    (compactFamily χ hG K hK x' hx' hx'K y' hy' hy'K hsq' A ⟨z, hz'⟩).comp e₀.toLinearMap =
      e₁.toLinearMap.comp (compactFamily χ hG K hK x hx hxK y hy hyK hsq A ⟨z, hz⟩) :=
  literalCompactOperator_congr χ K hK A d₀ d₁ (radical_isClosed x) (radical_isClosed y)
    (compactCover x) (compactCover y)
    (DynamicOppositeCanonicalScalar.radical_unimodular x hG)
    (DynamicOppositeCanonicalScalar.radical_unimodular y hG)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed x)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed y)
    hxK hyK (commonProjection_continuous χ x hx) (commonProjection_continuous χ y hy) hsq
    ex ey eu ev d₀' d₁' (radical_isClosed x') (radical_isClosed y') (compactCover x') (compactCover y')
    (DynamicOppositeCanonicalScalar.radical_unimodular x' hG)
    (DynamicOppositeCanonicalScalar.radical_unimodular y' hG)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed x')
    (DynamicOppositeCanonicalScalar.parabolic_isClosed y') hx'K hy'K
    (commonProjection_continuous χ x' hx') (commonProjection_continuous χ y' hy') hsq' z hz hz'

end Langlands.Plancherel.DynamicCommonLeviCompact
