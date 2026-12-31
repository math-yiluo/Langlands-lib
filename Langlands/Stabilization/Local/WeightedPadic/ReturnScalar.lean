import Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

/-! # Projecting a return numerator onto an irreducible representation -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel.StandardIntertwining
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.UnramifiedOperatorFamily

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u v


open private irreducibility_factor from Langlands.Stabilization.Local.WeightedPadic.IntertwiningBound
open private compactMap map_cross from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

/-- Scalar proportionality to one fixed family is a closed condition for weakly
continuous families, even when the fixed family vanishes identically. -/
theorem scalar_of_dense {V I Y : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace Y]
    (f : I → V) (g : Y → I → V) (hc : ∀ i (l : V →ₗ[ℂ] ℂ), Continuous fun y => l (g y i))
    {S : Set Y} (hd : Dense S) (h : ∀ y ∈ S, ∃ c : ℂ, ∀ i, g y i = c • f i) (y : Y) :
    ∃ c : ℂ, ∀ i, g y i = c • f i := by
  have he : ∃ b : Y → ℂ, Continuous b ∧ ∀ z ∈ S, ∀ i, g z i = b z • f i := by
    by_cases hn : ∃ i, f i ≠ 0
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hi
      refine ⟨_,hc i l,fun z hz j => ?_⟩
      obtain ⟨c,he⟩ := h z hz
      rw [he i,he j,map_smul,hl,smul_eq_mul,mul_one]
    · push Not at hn
      refine ⟨fun _ => 0,continuous_const,fun z hz i => ?_⟩
      obtain ⟨c,he⟩ := h z hz
      rw [he,hn,smul_zero,smul_zero]
  obtain ⟨b,hb,he⟩ := he
  refine ⟨b y,fun i => ?_⟩
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  have hz : l (g y i) = b y • l (f i) := by
    apply closure_minimal _ (isClosed_eq (hc i l) (hb.smul (continuous_const (y := l (f i))))) (hd y)
    intro z hzs
    change l (g z i) = b z • l (f i)
    rw [he z hzs,map_smul]
  rw [map_sub,map_smul,hz,sub_self] at hl
  exact zero_ne_one hl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0,u,v} ℂ (levi χ))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K, g = p.val * k.val)
  (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)

local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
local notation "d₀" => commonDecomposition χ ψ hψ
local notation "d₁" => commonDecomposition χ ψ' hψ'
local notation "U₀" => radical_isClosed ψ
local notation "U₁" => radical_isClosed ψ'


variable {B : SmoothRep.{0,u,v} ℂ (levi χ)}
  (q : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K B)
  (T : A.representation.IntertwiningMap B.representation)

local notation "T₀" => compactMap χ A K ψ hψ T
local notation "T₁" => compactMap χ A K ψ' hψ' T
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

private theorem map_numerator (he : q.region = p.region) (z : Xχ) (hz : z ∈ q.regularRegion)
    (v : CompactInductionPicture d₀ K A) :
    T₁ (p.presentation.numerator z v) = p.presentation.denominator.val z •
      q.presentation.continuedOperator ⟨z,hz⟩ (T₀ v) := by
  change _ = p.presentation.denominator.val z •
    ((q.presentation.denominator.val z)⁻¹ • q.presentation.numerator z (T₀ v))
  rw [smul_comm,← map_cross χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T he v z,
    inv_smul_smul₀ hz]

variable (p' : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A)
  (q' : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK B)

local notation "hδ₀" => DynamicOppositeCanonicalScalar.radical_unimodular ψ hG
local notation "hδ₁" => DynamicOppositeCanonicalScalar.radical_unimodular ψ' hG
local notation "hP₀" => DynamicOppositeCanonicalScalar.parabolic_isClosed ψ
local notation "hP₁" => DynamicOppositeCanonicalScalar.parabolic_isClosed ψ'
local notation "hr₀" => commonProjection_continuous χ ψ hψ
local notation "hr₁" => commonProjection_continuous χ ψ' hψ'
local notation "hp" => DynamicOppositeCanonicalScalar.parameterProjection_continuous χ
local notation "hL" => parameterScheme_isConnectedReductive χ hG
local notation "Js" => (fun z : q.region => pairFamily χ K hK ψ hψ ψ' hψ' q.modulus
  B ⟨z.val, q.converges z.property⟩)
local notation "Jq" => (fun z : q'.region => pairFamily χ K hK ψ' hψ' ψ hψ q'.modulus
  B ⟨z.val, q'.converges z.property⟩)

private theorem composite_scalar (x : ↥(q.regularRegion ∩ q'.regularRegion))
    (hi : (UnramifiedLeviInduction d₀ U₀ (leviNormCharacters χ)
      (parameterTransport χ x.val) B).IsIrreducible) :
    ∃ c : ℂ, q.presentation.continuedComposite q'.presentation x = c • LinearMap.id :=
  continuedInductionComposite_generic_scalar (parameterScheme χ) hp hL
    d₀ U₀ hδ₀ d₁ U₁ hδ₁ K hK hP₀ hP₁ hψK hψ'K hr₀ hr₁ (parameterHomeomorph χ)
    (DynamicOppositeCanonicalScalar.normCharacters_continuous χ) B Js Jq
    q.presentation q'.presentation q.isOpen_region q.nonempty_region (fun _ hz => hz)
    q'.isOpen_region q'.nonempty_region (fun _ hz => hz) (D := {x.val})
    (fun _ hz => (Set.mem_singleton_iff.mp hz).symm ▸ hi) ⟨x.val, rfl, x.property⟩

/-- On the full unitary torus the composite of the two numerators acts by
one scalar after any intertwiner to an irreducible summand. -/
theorem projected_scalar (he : q.region = p.region) (he' : q'.region = p'.region)
    (hi : B.IsIrreducible) (ha : B.IsAdmissible) (hu : IsUnitarizable B.representation)
    (y : Xu) : ∃ c : ℂ, ∀ f : CompactInductionPicture d₀ K A,
      T₀ (p'.presentation.numerator (unitaryParameter χ y)
        (p.presentation.numerator (unitaryParameter χ y) f)) = c • T₀ f := by
  obtain ⟨a,ha',hi'⟩ := irreducibility_factor χ hG B ψ hψ hi ha hu
  let b : Rχ := a * (q.presentation.denominator * q'.presentation.denominator)
  let := rationalUnramifiedRegularFunctions_isDomain (parameterScheme χ) hp hL
  have hb : b ≠ 0 := mul_ne_zero ha' (mul_ne_zero
    (q.presentation.denominator_ne_zero q.nonempty_region)
    (q'.presentation.denominator_ne_zero q'.nonempty_region))
  let g (w : Xχ) (f : CompactInductionPicture d₀ K A) :=
    T₀ (p'.presentation.numerator w (p.presentation.numerator w f))
  refine scalar_of_dense (fun f => T₀ f) (fun w => g (unitaryParameter χ w)) ?_
    (dense_unitary_regular_nonzero χ hG b hb) ?_ y
  · intro f l
    have hunit : Continuous (unitaryParameter χ) := continuous_induced_rng.2 continuous_subtype_val
    exact (continuous_of_polynomial_univ (fun w => l (g w f))
      ((((p'.presentation.polynomial.comp p.presentation.polynomial) f).linearMap T₀).linearMap l)).comp hunit
  · intro w hw
    let z := unitaryParameter χ w
    change a.val z * (q.presentation.denominator.val z * q'.presentation.denominator.val z) ≠ 0 at hw
    obtain ⟨hir,hreg⟩ := mul_ne_zero_iff.mp hw
    have hz : z ∈ q.regularRegion ∩ q'.regularRegion := mul_ne_zero_iff.mp hreg
    have hi₀ := (Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv d₀ U₀ hδ₀
      (twistObject χ z B))).mp (hi' w hir)
    obtain ⟨c,hc⟩ := composite_scalar χ hG K hK ψ hψ hψK ψ' hψ' hψ'K q q' ⟨z,hz⟩ hi₀
    refine ⟨p'.presentation.denominator.val z * (p.presentation.denominator.val z * c),fun f => ?_⟩
    have heq : q'.presentation.continuedOperator ⟨z,hz.2⟩
        (q.presentation.continuedOperator ⟨z,hz.1⟩ (T₀ f)) = c • T₀ f := LinearMap.congr_fun hc (T₀ f)
    change T₀ (p'.presentation.numerator z (p.presentation.numerator z f)) = _
    rw [map_numerator χ hG A K hK ψ' hψ' hψ'K ψ hψ hψK p' q' T he' z hz.2,
      map_numerator χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T he z hz.1,
      map_smul,heq,mul_smul,mul_smul]

end Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
