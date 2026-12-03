import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryDualFamily
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueContinuedPairs

/-! # The dual identity of the auxiliary test vectors for the continued factors

If the dual identity of `RationalWeakExpansionAuxiliaryDualFamily` holds on a nonempty open set
of parameters, clearing denominators and the identity theorem for polynomial functions give it
for the continued compact factors of two continued pairs at any parameter where the pairs are
regular. -/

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


local instance auxiliaryContinuedAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryContinuedLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryContinuedLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryContinuedLeviFiniteType (J : Set (characterLattice T)) :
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

local instance auxiliaryContinuedPointTopology : TopologicalSpace (rationalPoints M₀) :=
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


/-- Composing a cleared operator `N = d • A` with a linear map `e` gives `d • (e ∘ A)`. -/
theorem comp_eq_smul_comp_of_eq {S₀ T₀ U₀ : Type*} [AddCommMonoid S₀] [Module ℂ S₀]
    [AddCommMonoid T₀] [Module ℂ T₀] [AddCommMonoid U₀] [Module ℂ U₀] (e : T₀ →ₗ[ℂ] U₀)
    {N A : S₀ →ₗ[ℂ] T₀} {d : ℂ} (h : N = d • A) : e ∘ₗ N = d • (e ∘ₗ A) := by
  subst h
  exact LinearMap.comp_smul e d A

/-- **The continued dual identity from cleared operator families.** Let `Np`, `Nm` be polynomial
operator families and `dp`, `dm` regular functions on the unramified characters of a connected
reductive group `M`. Suppose that on a nonempty open set `D` we have `Np(y) = dp(y) Ap(y)` and
`Nm(y⁻¹) = dm(y⁻¹) Am(y)`, where the operators `Ap(y)`, `Am(y)` satisfy
`a ∑ⱼ β(Ap(y) uⱼ, τ) β(Ap(y) v, e(Am(y) bⱼ)) = β(Ap(y) v, τ)` for all `v`. If `dp(x₀) ≠ 0`
and `dm(x₀⁻¹) ≠ 0`, then `P = dp(x₀)⁻¹ Np(x₀)` and `Q = dm(x₀⁻¹)⁻¹ Nm(x₀⁻¹)` satisfy
`a ∑ⱼ β(P uⱼ, τ) β(P v, e(Q bⱼ)) = β(P v, τ)`. -/
theorem continuedDualIdentity_of_clearing (M : GroupScheme (Spec (CommRingCat.of F)))
    [TopologicalSpace (GroupScheme.rationalPoints M)]
    (hp : Continuous (rationalValuationImageProjection M))
    (hM : GroupScheme.IsConnectedReductive M)
    {Sp Sm Tp Tm Tm' : Type*} [AddCommGroup Sp] [Module ℂ Sp] [AddCommGroup Sm] [Module ℂ Sm]
    [AddCommGroup Tp] [Module ℂ Tp] [AddCommGroup Tm] [Module ℂ Tm]
    [AddCommGroup Tm'] [Module ℂ Tm']
    (β : Tp →ₗ[ℂ] Tm →ₗ[ℂ] ℂ) (τ : Tm) (a : ℂ) {r : ℕ} (u : Fin r → Sp) (b : Fin r → Sm)
    (Np : unramifiedCharacters (fun ψ => (rationalNormCharacters M ψ).toMul) → Sp →ₗ[ℂ] Tp)
    (Nm : unramifiedCharacters (fun ψ => (rationalNormCharacters M ψ).toMul) → Sm →ₗ[ℂ] Tm')
    (e : Tm' →ₗ[ℂ] Tm)
    (hNp : IsPolynomialOperatorOn Set.univ (fun y => Np y.val))
    (hNm : IsPolynomialOperatorOn Set.univ (fun y => Nm y.val))
    (dp dm : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters M ψ).toMul))
    {D : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters M ψ).toMul))}
    (hD : IsOpen D) (hDne : D.Nonempty)
    (Ap : ∀ y ∈ D, Sp →ₗ[ℂ] Tp) (Am : ∀ y ∈ D, Sm →ₗ[ℂ] Tm')
    (hcp : ∀ y (hy : y ∈ D), Np y = dp.val y • Ap y hy)
    (hcm : ∀ y (hy : y ∈ D), Nm y⁻¹ = dm.val y⁻¹ • Am y hy)
    (hid : ∀ y (hy : y ∈ D) (v : Sp),
      a * ∑ j, β (Ap y hy (u j)) τ * β (Ap y hy v) (e (Am y hy (b j))) = β (Ap y hy v) τ)
    (x₀ : unramifiedCharacters (fun ψ => (rationalNormCharacters M ψ).toMul))
    (hdp : dp.val x₀ ≠ 0) (hdm : dm.val x₀⁻¹ ≠ 0)
    {P : Sp →ₗ[ℂ] Tp} {Qm : Sm →ₗ[ℂ] Tm'} (hP : (dp.val x₀)⁻¹ • Np x₀ = P)
    (hQ : (dm.val x₀⁻¹)⁻¹ • Nm x₀⁻¹ = Qm) (v : Sp) :
    a * ∑ j, β (P (u j)) τ * β (P v) (e (Qm (b j))) = β (P v) τ := by
  have hNm' : IsPolynomialOperatorOn Set.univ (fun y => e ∘ₗ Nm y.val) := hNm.postcomp e
  have hid' : ∀ y ∈ D, a * ∑ j, β (Np y (u j)) τ * β (Np y v) ((e ∘ₗ Nm y⁻¹) (b j)) =
      dp.val y * dm.val y⁻¹ * β (Np y v) τ := fun y hy =>
    clearedDualIdentity_of_eq β τ a u b (Ap y hy) (Np y) (e ∘ₗ Am y hy) (e ∘ₗ Nm y⁻¹)
      (dp.val y) (dm.val y⁻¹) (hcp y hy) (comp_eq_smul_comp_of_eq e (hcm y hy)) v (hid y hy v)
  have hx := clearedDualIdentity_continuation M hp hM β τ a u b Np (fun y => e ∘ₗ Nm y) hNp
    hNm' dp dm hD hDne v hid' x₀
  have key := dualIdentity_of_cleared β τ a u b (Np x₀) (e ∘ₗ Nm x₀⁻¹) (dp.val x₀)
    (dm.val x₀⁻¹) hdp hdm v hx
  have hQ' : (dm.val x₀⁻¹)⁻¹ • (e ∘ₗ Nm x₀⁻¹) = e ∘ₗ Qm := by
    rw [← hQ]
    exact (LinearMap.comp_smul e _ _).symm
  rw [hP, hQ'] at key
  exact key

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)
  (Q : OpenSubgroup (rationalPoints G))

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
local notation "θ₊" => CommGroupScheme.groupHom ζ' ≫ i

variable (K' : OpenSubgroup (rationalPoints L)) (hK' : IsCompact (K' : Set (rationalPoints L)))
  (hPK' : ∀ g : rationalPoints L, ∃ p : DynamicOppositeStandardIntertwining.parabolic χs,
    ∃ k : K', g = (p : rationalPoints L) * (k : rationalPoints L))
  (hCST : CentralSplitTorusCharacterStatement.{u})

set_option hygiene false in
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK hCST B K' hK' hPK'
set_option hygiene false in
local notation "Q'" => lowerTestSubgroup K' ιG₊ Q.toSubgroup

set_option hygiene false in
local notation "νS" => ((pairQuotientMeasure K hK ψ₊ ψ₋
  (sourceTestOrbit (radical ψ₊) (radical ψ₋) Q)).toReal : ℂ)
set_option hygiene false in
local notation "γK" => ((RationalDynamicSource.gammaReal θ₊ K hK : ℝ) : ℂ)
set_option hygiene false in
local notation "μQ" => ((CompactInduction.measure K hK (compactTestSupport
  (DynamicOppositeStandardIntertwining.parabolic ψ₊) K
  (Q.toSubgroup.subgroupOf K.toSubgroup))).toReal : ℂ)
set_option hygiene false in
local notation "μQ'" => ((CompactInduction.measure K' hK' (compactTestSupport
  (DynamicOppositeStandardIntertwining.parabolic χs) K' Q')).toReal : ℂ)


set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv
  (DynamicOppositeStandardIntertwining.decomposition χs) K'
  (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm)

set_option hygiene false in
local notation "dS" => DynamicOppositeStandardIntertwining.decomposition χs
set_option hygiene false in
local notation "BS" => SmoothRep.pullback (eₛ).symm B
set_option hygiene false in
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK hCST
  B.contragredient K' hK' hPK'
set_option hygiene false in
local notation "f₋" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₋)
set_option hygiene false in
local notation "Pair₊" => ContinuedPair ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ A₊(B)
set_option hygiene false in
local notation "Pair₋" => ContinuedPair ψ₋ hG K hK θs c₋.symm fθ ψ₋ rfl f₋
  (conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ B.contragredient)
set_option hygiene false in
local notation "parH₊" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "parH₋" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

include hG hi hν hζ hn hζ' hCST in
/-- **The dual identity for the continued factors.** Let `D` be a nonempty open set of
parameters `y` of `M` at which all hypotheses of `sum_negativeFactor_dualFamily` hold (at `y`
for the positive factor and at `y⁻¹` for the negative factor), for a fixed functional `x̌`, a
fixed lower test section `t` and a fixed dual family `(u, c, b)` for the average over `Q ∩ K`.
Let `B` be irreducible and admissible, let `pp` be a continued pair of the positive factor
regular at the auxiliary parameter of `x₀` and `pm` one of the negative factor regular at the
auxiliary parameter of `x₀⁻¹`, and let `C₊` and `C₋` be their continued compact factors at `x₀`
and `x₀⁻¹`. Then for every compact-picture section `v` of `Ind_P^G(B)`:
`γ⁻¹ ∑ⱼ ⟨C₊ uⱼ, δ t⟩_{K'} ⟨C₊ v, δ (C₋ bⱼ)⟩_{K'} = ⟨C₊ v, δ t⟩_{K'}`. -/
theorem sum_continuedFactor_dualFamily {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc) (hiB : B.IsIrreducible)
    (hB : B.IsAdmissible)
    (hnK : (n : rationalPoints G) ∈ K) (hQK : Q ≤ K)
    [Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B)]
    (hKL : ∀ k : K', ιG₊ (k : rationalPoints L) ∈ K)
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (hδ₁ : SquaredModulusCompatibility
      (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₊ θs)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K θs ψ₋)
    (hKs : CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋)
    (hQ : IsCompact (Q : Set (rationalPoints G)))
    (hQo : IsOuterTestSubgroup i ζ' (conjugatedCocharacter i ζ n) Q)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θ₊ → ∃ k : K', ιG₊ k = g)
    (hKP : ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊)
    (x : Č₊[B])
    (t : CompactInductionPicture dS K' (SmoothRep.pullback (eₛ).symm B.contragredient))
    (ht : ∀ q : Q', Induction.eval _ _ t q = dCLE B x)
    (ht0 : ∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      Q' → Induction.eval _ _ t k = 0)
    {D : Set (unramifiedCharacters ν₀)} (hDo : IsOpen D) (hDne : D.Nonempty)
    (hDp : D ⊆ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B)
    (hDm : ∀ y ∈ D,
      y⁻¹ ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient)
    (hz : ∀ y ∈ D, par₊ y ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B))
    (h₀ : ∀ y ∈ D, (par₊ y)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B])
    (hA : ∀ y ∈ D, (twistObject ψ₊ (par₊ y) A₊(B)).IsAdmissible)
    (hi₀ : ∀ y ∈ D, ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
      (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible)
    (hi₁ : ∀ y ∈ D, ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible)
    (h₁ : ∀ y ∈ D,
      par₋ y⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B])
    (h₂₀ : ∀ y ∈ D,
      par₋ y⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B])
    (hx : ∀ y ∈ D, x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (twistObject ψ₊ (par₊ y)⁻¹ Č₊[B]))
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup)
    {r : ℕ} (u : Fin r → CompactInductionPicture dM K B)
    (c : Fin r → CompactInductionPicture dM K B →ₗ[ℂ] ℂ)
    (b : Fin r → CompactInductionPicture dM K B.contragredient)
    (he : ∀ s, compactFixedAverage dM K hK Q B s = ∑ j, c j s • u j)
    (hb : ∀ j s, compactPictureDualPairing dM K hK B s (b j) = c j s)
    (pp : Pair₊) (x₀ : unramifiedCharacters ν₀) (hpp : parH₊ x₀ ∈ pp.regularRegion)
    (pm : Pair₋) (hpm : parH₋ x₀⁻¹ ∈ pm.regularRegion)
    (v : CompactInductionPicture dM K B) :
    γK⁻¹ * ∑ j, compactPictureDualPairing dS K' hK' BS
          (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp
            K' hK' hPK' (u j)) (δ t) *
        compactPictureDualPairing dS K' hK' BS
          (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp
            K' hK' hPK' v)
          (δ (cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK B.contragredient
            pm x₀⁻¹ hpm K' hK' hPK' (b j))) =
      compactPictureDualPairing dS K' hK' BS
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B pp x₀ hpp
          K' hK' hPK' v) (δ t) := by
  have hcof := compactOpenCofinal_of_isClosed (isClosed_standardLeviPoints i ν (rootSet i ν I))
  have hB' : B.contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof B).mpr hB
  have hiB' : B.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof B hB).mpr hiB
  have hKLm : ∀ k : K', lowerPointHom I' (-ζ') a₋ (k : rationalPoints L) ∈ K := fun k =>
    (lowerPointHom_eq_of_centralizer I' ζ' a₊ (-ζ') a₋ k) ▸ hKL k
  have hUo : IsOpen (Inv.inv ⁻¹' D : Set (unramifiedCharacters ν₀)) :=
    hDo.preimage continuous_inv
  have hUD : (Inv.inv ⁻¹' D : Set (unramifiedCharacters ν₀)) ⊆
      cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient :=
    fun y hy => by simpa only [inv_inv] using hDm y⁻¹ hy
  obtain ⟨dp, Np, hNp, hcp, hdp, hvp⟩ := exists_continuedPair_clearing hG hi hν I I' hζ n hn ζ'
    a₊ K hK hPK hCST B K' hK' hPK' sc hsc hiB hB hKL hDo hDp pp x₀ hpp
  obtain ⟨dm, Nm, hNm, hcm, hdm, hvm⟩ := exists_continuedPair_clearing hG hi hν I I' hζ n hn
    (-ζ') a₋ K hK hPK hCST B.contragredient K' hK' hPK' sc hsc hiB' hB' hKLm hUo hUD pm x₀⁻¹ hpm
  exact continuedDualIdentity_of_clearing M₀ (continuous_rationalValuationImageProjection _)
    (lowerAmbient_isConnectedReductive hG hi hν I) (compactPictureDualBilin dS K' hK' BS) (δ t)
    γK⁻¹ u b Np Nm (δ).toLinearEquiv.toLinearMap hNp hNm dp dm hDo hDne
    (fun y hy => F₊ ⟨y, hDp hy⟩) (fun y hy => F₋ ⟨y⁻¹, hDm y hy⟩) hcp
    (fun y hy => hcm y⁻¹ (by simpa only [Set.mem_preimage, inv_inv] using hy))
    (fun y hy v => sum_negativeFactor_dualFamily hG hi hν I I' hζ n hn hζ' K hK hPK B y Q K' hK'
      hPK' hCST hδ₁ (h₁ y hy) hQ x (hx y hy) hnK hQK hKL (hDp hy) (hDm y hy) hδ hδ₀ (hz y hy)
      (h₀ y hy) (hA y hy) (hi₀ y hy) (hi₁ y hy) hK₁₀ hK₂₁ hKs (h₂₀ y hy) hQo hQK' hKP t ht ht0
      u c b he hb v)
    x₀ hdp hdm hvp hvm v

end Lower

end Langlands.HarishChandraSchwartz.WeakExpansion
