import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionJointDomainProof

/-! # The joint convergence domain of the four integrals of the test-vector chain (statement) -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

universe u uV

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance chainDomainAmbientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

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
  cFamilyRadicalMeasurableSpace cFamilyRadicalBorelSpace cFamilyIntersectionMeasurableSpace
  cFamilyIntersectionBorelSpace cFamilyQuotientMeasurableSpace cFamilyQuotientBorelSpace

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψpos" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψneg" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

/-- **The convergence domain of the test-vector chain.** For smooth representations `A` and `A'`
of the Levi `Z_G(θ_s)(F)` (in the application, the conjugates of `π` and of its smooth dual), the
set of unramified parameters `w` of `Z_G(θ_s)(F)` such that
- the standard integral from `s·P = P(θ_s)` to `P_s = P(ψ₊)` on `A` converges fully at `w`,
- the standard integral from `s·P` to `P̃_s = P(ψ₋)` on `A'` converges fully at `w⁻¹`,
- the standard integral from `P_s` to `s·P` on `A'` converges fully at `w⁻¹`,
- the standard integral from `P_s` to `P̃_s` on `A'` converges fully at `w⁻¹`,
all for the pair quotient measures normalized at `K` (`pairFullDomainRegion`). -/
def chainDomain (A A' : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi θs)) :
    Set (unramifiedCharacters (normCharacters θs)) :=
  {w | w ∈ pairFullDomainRegion θs K hK θs rfl ψpos A ∧
    w⁻¹ ∈ pairFullDomainRegion θs K hK θs rfl ψneg A' ∧
    w⁻¹ ∈ pairFullDomainRegion θs K hK ψpos
      (centralizer_auxiliary hG hi hν I I' hζ n hn ζ' (outerCentralizer_pos hG hi hν I' hζ'))
      θs A' ∧
    w⁻¹ ∈ pairFullDomainRegion θs K hK ψpos
      (centralizer_auxiliary hG hi hν I I' hζ n hn ζ' (outerCentralizer_pos hG hi hν I' hζ'))
      ψneg A'}

/-- **The test-vector chain converges on a nonempty open set.** For admissible unitarizable
smooth representations `A`, `A'` of `Z_G(θ_s)(F)` and a compact open subgroup `K` with
`G(F) = (s·P)(F) K` and `G(F) = P_s(F) K`, the convergence domain `chainDomain` of the four
standard integrals has nonempty interior. -/
def ChainDomainInteriorNonemptyStatement : Prop :=
  ∀ A A' : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi θs),
    A.IsAdmissible → IsUnitarizable A.representation →
    A'.IsAdmissible → IsUnitarizable A'.representation →
    (∀ g : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic θs,
      ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G)) →
    (∀ g : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ψpos,
      ∃ k : K, g = (p : rationalPoints G) * (k : rationalPoints G)) →
    (interior (chainDomain hG hi hν I I' hζ hζ' n hn K hK A A')).Nonempty

end Langlands.HarishChandraSchwartz.WeakExpansion
