import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryDualVector
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryTestIntegral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerTestSection

/-! # The negative auxiliary factor applied to the auxiliary dual vector

The negative auxiliary factor `F₋`, at the inverse parameter, maps the auxiliary dual vector `ǔ`
of the test functional `x̌` on an outer test subgroup `Q` to `ν(S)` times the lower test section
with value `dualConjugateLinearEquiv … B x̌` on the lower test subgroup of `Q`. Here `ν(S)` is
the measure of the image of `Q ∩ U(ψ₋)` in `(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`. The proof writes `F₋` as
compact translation, compact standard integral and lower restriction, composes the reverse
integral `J_{s·P|P_s}` with `J_{P̃_s|s·P}` into `J_{P̃_s|P_s}` (Waldspurger IV.1 (12)), evaluates
the latter on the test vector, and identifies the lower restriction by the uniqueness of
test sections. -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open StandardIntertwining UnramifiedOperatorFamily ActualCommonLeviTensor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance auxiliaryImageAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryImageLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryImageLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryImageLeviFiniteType (J : Set (characterLattice T)) :
    LocallyOfFiniteType (Standard.leviScheme i ν J).X.hom :=
  leviScheme_locallyOfFiniteType i ν J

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

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

attribute [local instance] ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "a₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "a₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "c₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ' a₊
set_option hygiene false in
local notation "c₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') a₋
set_option hygiene false in
local notation "A₊(" B ")" => conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B
set_option hygiene false in
local notation "Č₊[" B "]" => (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).contragredient
set_option hygiene false in
local notation "Č₋[" B "]" => conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ (B).contragredient
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'

local instance auxiliaryImagePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₊" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊)
set_option hygiene false in
local notation "Lc₊" => cFactorCompactTranslation hG hi hν I I' hζ n hn ζ' a₊ K hK hPK
set_option hygiene false in
local notation "Lc₋" => cFactorCompactTranslation hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)
  (hδ₁ : SquaredModulusCompatibility
    (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
    (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
  (z : unramifiedCharacters ν₀)
  (h₁ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B])
  (Q : OpenSubgroup (rationalPoints G)) (hQ : IsCompact (Q : Set (rationalPoints G)))
  (x : Č₊[B]) (hx : x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup)


set_option hygiene false in
local notation "ǔ" => auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx
set_option hygiene false in
local notation "T₋" => negativeBaseTestVector hG hi hν I I' hζ n hn hζ' B z Q hQ x hx
set_option hygiene false in
local notation "N₋" =>
  negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx
set_option hygiene false in
local notation "f₋" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₋)
set_option hygiene false in
local notation "θ₊" => CommGroupScheme.groupHom ζ' ≫ i
set_option hygiene false in
local notation "θ₋" => CommGroupScheme.groupHom (-ζ') ≫ i
set_option hygiene false in
local notation "νS" => ((pairQuotientMeasure K hK ψ₊ ψ₋
  (sourceTestOrbit (radical ψ₊) (radical ψ₋) Q)).toReal : ℂ)
set_option hygiene false in
local notation "Y₋" => compactEquiv ψ₋ hG K hK ψ₋ rfl f₋ (par₋ z⁻¹) Č₋[B]
  (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ rfl hδ₂₀ Č₋[B] ⟨_, h₂₀⟩ T₋)

include hG hi hν hζ hn hζ' in
/-- The compact translation by `n` (for the negative factor at `z⁻¹`) of the auxiliary dual
vector is `negativeBaseReverseSection`. -/
theorem cFactorCompactTranslation_auxiliaryDualVector :
    Lc₋ B.contragredient z⁻¹ ǔ = N₋ :=
  (LinearEquiv.ofBijective (Lc₋ B.contragredient z⁻¹)
    (cFactorCompactTranslation_bijective hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
      B.contragredient z⁻¹)).apply_symm_apply _

include hG hi hν hζ hn hζ' in
/-- **The two reverse integrals compose.** If `K` splits along `(ψ₊, θ_s)` and `(θ_s, ψ₋)` and
the three integrals converge at `par₋ z⁻¹`, the compact integral `J_{P̃_s|s·P}` maps
`negativeBaseReverseSection` to the compact picture of `J_{P̃_s|P_s}` of the test vector. -/
theorem compactFamily_negativeBaseReverseSection
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hδ₂₁ : SquaredModulusCompatibility (commonDecomposition ψ₋ θs c₋.symm)
      (radical_isClosed θs) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (hδ₂₀ : SquaredModulusCompatibility (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (w : pairFullDomainRegion ψ₋ K hK θs c₋.symm ψ₋ Č₋[B]) (hw : w.val = par₋ z⁻¹)
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B]) :
    compactFamily ψ₋ hG K hK θs c₋.symm fθ ψ₋ rfl f₋ hδ₂₁ Č₋[B] w N₋ = Y₋ := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨w, h₂₁⟩ := w
  change w = par₋ z⁻¹ at hw
  subst hw
  rw [ActualCommonLeviV3.compactFamily_eq_compactEquiv]
  refine congrArg (compactEquiv ψ₋ hG K hK ψ₋ rfl f₋ (par₋ z⁻¹) Č₋[B]) ?_
  rw [negativeBase_pairFamily_comp hG hi hν I I' hζ n hn hζ' K hK hK₁₀ hK₂₁ hδ₁ hδ₂₁ hδ₂₀ Č₋[B]
    (par₋ z⁻¹) h₁ h₂₁ h₂₀ T₋]
  exact congrArg (pairFamily ψ₋ K hK θs c₋.symm ψ₋ rfl hδ₂₁ Č₋[B] ⟨_, h₂₁⟩)
    ((compactEquiv ψ₋ hG K hK θs c₋.symm fθ (par₋ z⁻¹) Č₋[B]).symm_apply_apply _)

include hG hi hν hζ hn hζ' in
/-- On `Q ∩ K`, the compact picture of `J_{P̃_s|P_s}` of the test vector takes the value
`ν(S) • dualConjugateLinearEquiv … B x̌`, where `S` is the image of `Q ∩ U(ψ₋)` in
`(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`. This uses the opposite Iwahori factorization of `Q` for `P(ψ₊)`. -/
theorem negativeImage_eval_of_mem
    (hδ₂₀ : SquaredModulusCompatibility (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hfac : DynamicOppositeNonvanishing.HasOppositeIwahoriFactorization ψ₊ Q)
    (k : K) (hk : (k : rationalPoints G) ∈ Q) :
    Induction.eval _ _ Y₋ k = νS • dCLE B x := by
  rw [compactEquiv_eval]
  have h1 : Induction.eval _ _
        (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ rfl hδ₂₀ Č₋[B] ⟨_, h₂₀⟩ T₋)
        ((1 : rationalPoints G) * (k : rationalPoints G)) =
      Induction.eval _ _
        (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ rfl hδ₂₀ Č₋[B] ⟨_, h₂₀⟩ T₋) 1 :=
    ActualCommonLeviV3.pairFamily_sourceTestVector_eval_mul ψ₋ Č₋[B] K ψ₊ (c₊.trans c₋.symm) ψ₋
      rfl hK hδ₂₀ ⟨_, h₂₀⟩ Q hQ (dCLE B x) _ 1 ⟨_, hk⟩
  rw [one_mul] at h1
  exact h1.trans (ActualCommonLeviV3.pairFamily_sourceTestVector_eval_one ψ₋ Č₋[B] K ψ₊
    (c₊.trans c₋.symm) ψ₋ rfl hG hK hδ₂₀ ⟨_, h₂₀⟩ Q hQ hfac (dCLE B x) _)

include hG hi hν hζ hn hζ' in
/-- For an outer test subgroup `Q`, the compact picture of `J_{P̃_s|P_s}` of the test vector
vanishes on `K ∩ M(ζ')` outside `(P(ψ₊) ∩ M(ζ'))(Q ∩ M(ζ'))`. -/
theorem negativeImage_eval_eq_zero
    (hδ₂₀ : SquaredModulusCompatibility (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (k : K) (hm : (k : rationalPoints G) ∈ DynamicOppositeStandardIntertwining.levi θ₊)
    (hmQ : ¬ ∃ p ∈ DynamicOppositeStandardIntertwining.parabolic ψ₊,
      p ∈ DynamicOppositeStandardIntertwining.levi θ₊ ∧
      ∃ q ∈ Q, q ∈ DynamicOppositeStandardIntertwining.levi θ₊ ∧ (k : rationalPoints G) = p * q) :
    Induction.eval _ _ Y₋ k = 0 := by
  rw [compactEquiv_eval]
  exact pairFamily_auxiliaryTestVector_eval_eq_zero hG hi ψ₋ Č₋[B] K hK (c₊.trans c₋.symm) rfl
    hδ₂₀ ⟨_, h₂₀⟩ Q hQ hQo (dCLE B x) _ hm hmQ

section Lower

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "L" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "ιG₊" => lowerPointHom I' ζ' a₊
set_option hygiene false in
local notation "ιG₋" => lowerPointHom I' (-ζ') a₋

variable (K' : OpenSubgroup (rationalPoints L)) (hK' : IsCompact (K' : Set (rationalPoints L)))
  (hPK' : ∀ g : rationalPoints L, ∃ p : DynamicOppositeStandardIntertwining.parabolic χs,
    ∃ k : K', g = (p : rationalPoints L) * (k : rationalPoints L))

set_option hygiene false in
local notation "Rc₋" => cFactorCompactRestriction hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
  B.contragredient K' hK' hPK'

include hG hi hν hζ hn hζ' in
/-- **The lower restriction of `J_{P̃_s|P_s}` of the test vector.** Let `K'` map into `K` and
cover the points of `Q ∩ M(ζ')`. The lower restriction (for the negative factor) of the compact
picture of `J_{P̃_s|P_s}` of the test vector is `ν(S)` times any lower section `t` with value
`dualConjugateLinearEquiv … B x̌` on the lower test subgroup of `Q` and vanishing off
`(P(χ_s) ∩ K')` times that subgroup. -/
theorem cFactorCompactRestriction_negativeImage
    (hδ₂₀ : SquaredModulusCompatibility (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋))
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (w : unramifiedCharacters ν₀)
    (t : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition χs) K'
      (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : lowerTestSubgroup K' ιG₊ Q.toSubgroup,
      Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      (lowerTestSubgroup K' ιG₊ Q.toSubgroup) → Induction.eval _ _ t k = 0) :
    Rc₋ w Y₋ = νS • t := by
  have hι : ∀ l : rationalPoints L, ιG₋ l = ιG₊ l := fun l =>
    (lowerPointHom_eq_of_centralizer I' ζ' a₊ (-ζ') a₋ l).symm
  have hlevi : DynamicOppositeStandardIntertwining.levi θ₋ =
      DynamicOppositeStandardIntertwining.levi θ₊ :=
    levi_eq_of_centralizer_eq θ₋ θ₊ θ₋ rfl (a₋.trans a₊.symm)
  have hKLn : ∀ k : K', ιG₋ (k : rationalPoints L) ∈ K := fun k => by
    rw [hι]
    exact hKL k
  have hsub : lowerTestSubgroup K' ιG₋ Q.toSubgroup = lowerTestSubgroup K' ιG₊ Q.toSubgroup :=
    Subgroup.ext fun k => by
      change ιG₋ (k : rationalPoints L) ∈ Q.toSubgroup ↔ ιG₊ (k : rationalPoints L) ∈ Q.toSubgroup
      rw [hι]
  have hP : ∀ l : rationalPoints L, ιG₋ l ∈ DynamicOppositeStandardIntertwining.parabolic ψ₊ →
      l ∈ DynamicOppositeStandardIntertwining.parabolic χs := fun l hl =>
    mem_lowerParabolic_of_lowerPointHom_mem hG hi hν I I' hζ n hn ζ' a₊ l (by
      rw [← hι l]
      exact hl)
  have hQK'n : ∀ g ∈ Q.toSubgroup, g ∈ DynamicOppositeStandardIntertwining.levi θ₋ →
      ∃ k : K', ιG₋ k = g := fun g hg hgL => by
    obtain ⟨k, hk⟩ := hQK' g hg (by
      rw [← hlevi]
      exact hgL)
    exact ⟨k, (hι k).trans hk⟩
  have hv0 : ∀ k : K, (k : rationalPoints G) ∈ DynamicOppositeStandardIntertwining.levi θ₋ →
      (¬ ∃ p ∈ DynamicOppositeStandardIntertwining.parabolic ψ₊,
        p ∈ DynamicOppositeStandardIntertwining.levi θ₋ ∧ ∃ q ∈ Q.toSubgroup,
          q ∈ DynamicOppositeStandardIntertwining.levi θ₋ ∧ (k : rationalPoints G) = p * q) →
        Induction.eval _ _ Y₋ k = 0 := fun k hk hnot => by
    rw [hlevi] at hk hnot
    exact negativeImage_eval_eq_zero hG hi hν I I' hζ n hn hζ' K hK hPK B z Q hQ x hx hδ₂₀ h₂₀ hQo k
      hk hnot
  refine compactPicture_eq_of_test (DynamicOppositeStandardIntertwining.decomposition χs) K' _
    (lowerTestSubgroup K' ιG₊ Q.toSubgroup) (νS • dCLE B x) _ _
    ?_ ?_ ?_ ?_
  · intro q
    have hq : ιG₋ ((q : K') : rationalPoints L) ∈ Q.toSubgroup := by
      rw [hι]
      exact q.2
    exact cFactorCompactRestriction_eval_lowerTest hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
      B.contragredient K' hK' hPK' hKLn w Y₋
      (fun k hk => negativeImage_eval_of_mem hG hi hν I I' hζ n hn hζ' K hK hPK B z Q hQ x hx hδ₂₀ h₂₀
        hQo.1 k hk) ⟨(q : K'), hq⟩
  · intro q
    exact congrArg (νS • ·) (ht q)
  · intro k hk
    have hk' : k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
        (lowerTestSubgroup K' ιG₋ Q.toSubgroup) := by
      rw [hsub]
      exact hk
    exact cFactorCompactRestriction_eval_eq_zero hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
      B.contragredient K' hK' hPK' hKLn w Y₋ hP hQK'n hv0 k hk'
  · intro k hk
    exact (congrArg (νS • ·) (ht0 k hk)).trans (smul_zero _)

include hG hi hν hζ hn hζ' in
/-- **The negative factor maps the auxiliary dual vector to a lower test section.** Let `K`
split along `(ψ₊, θ_s)` and `(θ_s, ψ₋)`, let the negative auxiliary factor converge at `z⁻¹`
and the composite integral `J_{P̃_s|P_s}` converge at the corresponding parameter, and let `Q`
be an outer test subgroup. If `K'` maps into `K` and covers the points of `Q ∩ M(ζ')`, the
negative auxiliary factor at `z⁻¹` maps the auxiliary dual vector `ǔ` to `ν(S)` times any lower
section `t` with value `dualConjugateLinearEquiv … B x̌` on the lower test subgroup of `Q` and
vanishing off `(P(χ_s) ∩ K')` times that subgroup. -/
theorem cFactorOnCompact_auxiliaryDualVector (hCST : CentralSplitTorusCharacterStatement.{u})
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hD : z⁻¹ ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient)
    (h₂₀ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (t : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition χs) K'
      (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : lowerTestSubgroup K' ιG₊ Q.toSubgroup,
      Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      (lowerTestSubgroup K' ιG₊ Q.toSubgroup) → Induction.eval _ _ t k = 0) :
    cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK hCST B.contragredient K' hK' hPK'
      ⟨z⁻¹, hD⟩ ǔ = νS • t := by
  have hδ₂₁ : SquaredModulusCompatibility (commonDecomposition ψ₋ θs c₋.symm)
      (radical_isClosed θs) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋) :=
    squaredModulus_of_centralSplitTorusCharacter ψ₋ i (conjugatedCocharacter i ζ n) c₋.symm
      (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) rfl hCST hG hi
  have hδ₂₀ : SquaredModulusCompatibility (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊) (commonDecomposition ψ₋ ψ₋ rfl) (radical_isClosed ψ₋) :=
    squaredModulus_of_centralSplitTorusCharacter ψ₋ i
      (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) (c₊.trans c₋.symm)
      (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) rfl hCST hG hi
  have key : Rc₋ z⁻¹ (compactFamily ψ₋ hG K hK θs c₋.symm fθ ψ₋ rfl f₋ hδ₂₁ Č₋[B]
      (cFactorPairParameter hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient ⟨z⁻¹, hD⟩)
      (Lc₋ B.contragredient z⁻¹ ǔ)) = νS • t := by
    rw [cFactorCompactTranslation_auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z
        h₁ Q hQ x hx,
      compactFamily_negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ
        x hx hK₁₀ hK₂₁ hδ₂₁ hδ₂₀
        (cFactorPairParameter hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient ⟨z⁻¹, hD⟩)
        rfl h₂₀]
    exact cFactorCompactRestriction_negativeImage hG hi hν I I' hζ n hn hζ' K hK hPK B z Q hQ x hx
      K' hK' hPK' hδ₂₀ h₂₀ hQo hKL hQK' z⁻¹ t ht ht0
  rw [cFactorOnCompact_eq]
  exact key

end Lower

end Langlands.HarishChandraSchwartz.WeakExpansion
