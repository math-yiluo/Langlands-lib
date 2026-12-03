import Langlands.Representation.Plancherel.CompactFamilyTestDual
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryOuterCell

/-! # The integral between the two auxiliary parabolics of a test vector on an outer Levi -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Langlands.Plancherel Langlands.Plancherel.ActualCommonLeviV3
open Aubert.General Induction StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviContinuation ActualCommonLeviTensor ActualCommonLeviCompactTensor

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {α β : cocharacterLattice T}
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hψ : Dynamic.centralizer (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) =
    Dynamic.centralizer χ)
  (hψ' : Dynamic.centralizer (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) =
    Dynamic.centralizer χ)

set_option hygiene false in
local notation "ψ₊" => CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i
set_option hygiene false in
local notation "ψ₋" => CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i
set_option hygiene false in
local notation "θα" => CommGroupScheme.groupHom α ≫ i
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "h₀" => commonDecomposition χ ψ₊ hψ
set_option hygiene false in
local notation "h₁" => commonDecomposition χ ψ₋ hψ'
local notation "τ[" z "]" => A.twist (parameterTransport χ z).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ z))

include hG hi in
/-- **Support of the auxiliary integral of a test vector on the outer Levi.** Let `Q` be an
outer test subgroup for `α` and `β`, and `f` the test vector of `P(aux(α, β))` on `Q` with
value `v`. At every point `m` of the Levi subgroup `M(α)` outside
`(P(aux(α, β)) ∩ M(α))(Q ∩ M(α))`, the standard integral from `P(aux(α, β))` to
`P(aux(-α, β))` of `f` vanishes. -/
theorem pairFamily_auxiliaryTestVector_eval_eq_zero
    (hδ : SquaredModulusCompatibility h₀ (radical_isClosed ψ₊) h₁ (radical_isClosed ψ₋))
    (z : pairFullDomainRegion χ K hK ψ₊ hψ ψ₋ A)
    (Q : OpenSubgroup Γ) (hQ : IsCompact (Q : Set Γ)) (hQo : IsOuterTestSubgroup i α β Q)
    (v : A)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation h₀ (radical_isClosed ψ₊)
      τ[z.val]) (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup)
    {m : Γ} (hm : m ∈ DynamicOppositeStandardIntertwining.levi θα)
    (hmQ : ¬ ∃ p ∈ parabolic ψ₊, p ∈ DynamicOppositeStandardIntertwining.levi θα ∧
      ∃ k ∈ Q, k ∈ DynamicOppositeStandardIntertwining.levi θα ∧ m = p * k) :
    eval (parabolic ψ₋) (leviInflatedInducingRepresentation h₁ (radical_isClosed ψ₋) τ[z.val])
      (pairFamily χ K hK ψ₊ hψ ψ₋ hψ' hδ A z
        (sourceTestVector h₀ (radical_isClosed ψ₊) τ[z.val] Q hQ v hv)) m = 0 :=
  pairFamily_sourceTestVector_eval_eq_zero_of_levi χ A K ψ₊ hψ ψ₋ hψ' hK hδ z Q hQ v hv
    (decomposition θα) (auxiliaryParabolic_le_outer i α β)
    (outerRadical_le_auxiliaryParabolic i α β)
    (fun _ hx hu => eq_one_of_mem_outerParabolic_of_mem_negRadical i α hx hu)
    (fun _ hm _ hu => outerLevi_conj_mem_negRadical i α hm hu)
    (fun _ hk => IsOuterTestSubgroup.exists_mul_negRadical hG hi hQo hk)
    (fun k hk => IsOuterTestSubgroup.projection_mem hG hi hQo k hk)
    (fun _ hx => auxiliary_exists_mul_outer i hG hi α β hx) hm hmQ

end Langlands.HarishChandraSchwartz.WeakExpansion
