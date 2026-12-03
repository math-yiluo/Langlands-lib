import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryGoodDomain

/-! # The dual identity of the continued c-factors from a good open set

For an irreducible representation `B` of `M_I(F)`, square integrable modulo `C_M`, whose chain
domain `chainDomain` has nonempty interior, the parameters at which all hypotheses of
`sum_continuedFactor_dualFamily` hold contain a nonempty open set (`exists_goodDomain`). Using
such a set gives the dual identity for the continued compact factors at every parameter where
the two continued pairs are regular (`sum_continuedFactor_dualFamily_of_goodDomain`). -/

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

local instance auxiliaryGoodIdentityAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryGoodIdentityLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryGoodIdentityLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryGoodIdentityLeviFiniteType (J : Set (characterLattice T)) :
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

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "fM" => leviRationalPointHomeomorph i ν I

local instance auxiliaryGoodIdentityPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ M₀) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

/-! ### The parameters of the auxiliary factors -/

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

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
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm
set_option hygiene false in
local notation "θT" => thetaCharacterTransport hG hi hν I hζ n
set_option hygiene false in
local notation "CD(" B ")" => chainDomain hG hi hν I I' hζ hζ' n hn K hK
  (thetaConjugateRep hG hi hν I hζ n B) (thetaConjugateRep hG hi hν I hζ n (B).contragredient)
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₊" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊)

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

/-! ### A good open set of parameters -/

section Good

attribute [local instance] ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable
  ActualCommonLeviV3.leviBorel

variable [(CM).Normal] [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mq₀ : Measure (𝐌 ⧸ CM)) [mq₀.IsHaarMeasure]

/-- The parameters `y` with `θ_s(y)` in the interior of the chain domain form an open set. -/
theorem isOpen_chainDomainPreimage :
    IsOpen ((fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B)) :=
  isOpen_interior.preimage ((map_continuous θT).comp (map_continuous Φ))

/-- If the chain domain has nonempty interior, some parameter `y` has `θ_s(y)` in it. -/
theorem chainDomainPreimage_nonempty (hint : (interior CD(B)).Nonempty) :
    ((fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B)).Nonempty := by
  obtain ⟨w, hw⟩ := hint
  obtain ⟨z, rfl⟩ := (θT).surjective w
  obtain ⟨y, rfl⟩ := (Φ).surjective z
  exact ⟨y, Set.mem_preimage.mpr hw⟩

/-- A point of the interior of the chain domain lies in the chain domain. -/
theorem mem_chainDomain_of_mem_interior {w : unramifiedCharacters (normCharacters θs)}
    (hw : w ∈ interior CD(B)) : w ∈ CD(B) :=
  interior_subset hw

/-- A parameter `y` with `θ_s(y)` in the interior of the chain domain has `θ_s(y)` in it. -/
theorem mem_chainDomain_of_mem_preimage {y : unramifiedCharacters ν₀}
    (hy : y ∈ (fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B)) :
    θT (Φ y) ∈ CD(B) :=
  mem_chainDomain_of_mem_interior hG hi hν I I' hζ n hn K hK hζ' B (Set.mem_preimage.mp hy)

/-- The intersection of the chain-domain preimage with an open set is open. -/
theorem isOpen_chainDomainPreimage_inter {O : Set (unramifiedCharacters ν₀)} (hOo : IsOpen O) :
    IsOpen ((fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B) ∩ O) :=
  (isOpen_chainDomainPreimage hG hi hν I I' hζ n hn K hK hζ' B).inter hOo

/-- The chain-domain preimage meets every dense set. -/
theorem chainDomainPreimage_inter_nonempty (hint : (interior CD(B)).Nonempty)
    {O : Set (unramifiedCharacters ν₀)} (hOd : Dense O) :
    ((fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B) ∩ O).Nonempty :=
  hOd.inter_open_nonempty _ (isOpen_chainDomainPreimage hG hi hν I I' hζ n hn K hK hζ' B)
    (chainDomainPreimage_nonempty hG hi hν I I' hζ n hn K hK hζ' B hint)

/-- A dense open set `O` of parameters meets the parameters `y` with `θ_s(y)` in the interior of
the chain domain in a nonempty open subset of `O` on which `θ_s(y)` lies in the chain domain. -/
theorem exists_chainDomain_subset_of_dense (hint : (interior CD(B)).Nonempty)
    {O : Set (unramifiedCharacters ν₀)} (hOo : IsOpen O) (hOd : Dense O) :
    ∃ D ⊆ O, IsOpen D ∧ D.Nonempty ∧ ∀ y ∈ D, θT (Φ y) ∈ CD(B) :=
  ⟨(fun y : unramifiedCharacters ν₀ => θT (Φ y)) ⁻¹' interior CD(B) ∩ O, Set.inter_subset_right,
    isOpen_chainDomainPreimage_inter hG hi hν I I' hζ n hn K hK hζ' B hOo,
    chainDomainPreimage_inter_nonempty hG hi hν I I' hζ n hn K hK hζ' B hint hOd,
    fun _ hy => mem_chainDomain_of_mem_preimage hG hi hν I I' hζ n hn K hK hζ' B hy.1⟩

include hK hPK in
/-- `exists_dense_factorIrreducible` for the auxiliary cocharacter `ψ₊`. -/
theorem exists_dense_factorIrreducible_pos
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) :
    ∃ O : Set (unramifiedCharacters ν₀), IsOpen O ∧ Dense O ∧
      ∀ y ∈ O, ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
          (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible ∧
        ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
          (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible :=
  exists_dense_factorIrreducible hG hi hν I I' hζ n hn K hK hPK sc hs ζ' a₊ mq₀ B hq hiB

include hPK in
/-- **A good open set of parameters.** Let `B` be an irreducible representation of `M_I(F)`,
square integrable modulo `C_M`, such that the convergence domain `chainDomain` of the four
standard integrals of the test-vector chain (for the conjugates of `B` and of `B^∨` to the Levi
of `θ_s`) has nonempty interior. Then there is a nonempty open set `D` of unramified characters
`y` of `M_I(F)` such that `θ_s(y)` lies in `chainDomain` and both normalized inductions of the twist
of `ⁿB` by the auxiliary parameter of `y` (from `P(θ_s)` and from `P(ψ₊)`) are irreducible, for
every `y ∈ D`: the intersection of the open preimage of the interior of `chainDomain` with the
dense open set of `exists_dense_factorIrreducible`. -/
theorem exists_goodDomain
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) (hint : (interior CD(B)).Nonempty) :
    ∃ D : Set (unramifiedCharacters ν₀), IsOpen D ∧ D.Nonempty ∧
      (∀ y ∈ D, θT (Φ y) ∈ CD(B)) ∧
      ∀ y ∈ D, ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
          (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible ∧
        ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
          (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible := by
  obtain ⟨O, hOo, hOd, hO⟩ := exists_dense_factorIrreducible_pos hG hi hν I I' hζ n hn K hK hPK
    sc hs hζ' B mq₀ hq hiB
  obtain ⟨D, hDO, hDo, hDne, hDc⟩ := exists_chainDomain_subset_of_dense hG hi hν I I' hζ n hn K hK
    hζ' B hint hOo hOd
  exact ⟨D, hDo, hDne, hDc, fun y hy => hO y (hDO hy)⟩

end Good

/-! ### The dual identity at regular parameters -/

section Identity

variable (Q : OpenSubgroup (rationalPoints G))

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
local notation "Q'" => lowerTestSubgroup K' ιG₊ Q.toSubgroup

set_option hygiene false in
local notation "γK" => ((RationalDynamicSource.gammaReal θ₊ K hK : ℝ) : ℂ)
set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv
  (DynamicOppositeStandardIntertwining.decomposition χs) K'
  (SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm B).symm)

set_option hygiene false in
local notation "dS" => DynamicOppositeStandardIntertwining.decomposition χs
set_option hygiene false in
local notation "BS" => SmoothRep.pullback (eₛ).symm B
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

include hG hi hν hζ hn hζ' hCST hs in
/-- **The dual identity for the continued factors, from a good open set.** Let `B` be an
irreducible admissible representation of `M_I(F)` and `D` a nonempty open set of unramified
characters `y` of `M_I(F)` such that `θ_s(y)` lies in the convergence domain `chainDomain` of the
four standard integrals of the test-vector chain and both normalized inductions of the twist of
`ⁿB` by the auxiliary parameter of `y` are irreducible, for every `y ∈ D` (such a set exists by
`exists_goodDomain` if the chain domain has nonempty interior and `B` is square integrable
modulo the split centre). Take a compact open subgroup `Q ≤ K` satisfying the outer test
conditions and a smooth functional `x̌` on `ⁿB` fixed under the untwisted action of the Levi
projections of `P(ψ₊) ∩ Q`. Take a lower compact-picture section `t` for the pullback of `B^∨`
with value `dualConjugateLinearEquiv … B x̌` on the lower test subgroup and support in its test
support, and a dual family `(u, c, b)` for the average over `Q ∩ K`. Let `pp` be a continued
pair of the positive factor regular at the auxiliary parameter of `x₀` and `pm` one of the
negative factor regular at the auxiliary parameter of `x₀⁻¹`, and let `C₊`, `C₋` be their
continued compact factors at `x₀` and `x₀⁻¹`. For every compact-picture section `v` of
`Ind_P^G(B)` the identity is
`γ⁻¹ ∑ⱼ ⟨C₊ uⱼ, δ t⟩_{K'} ⟨C₊ v, δ (C₋ bⱼ)⟩_{K'} = ⟨C₊ v, δ t⟩_{K'}`.

This is `sum_continuedFactor_dualFamily` on `D`, whose remaining hypotheses at the points of `D`
are the lemmas of `RationalWeakExpansionAuxiliaryGoodDomain`. -/
theorem sum_continuedFactor_dualFamily_of_goodDomain
    (hiB : B.IsIrreducible) (hB : B.IsAdmissible)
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
    (hDc : ∀ y ∈ D, θT (Φ y) ∈ CD(B))
    (hDi : ∀ y ∈ D, ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
          (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible ∧
        ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
          (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ y) A₊(B))).IsIrreducible)
    (hx : x ∈ fixedVectors ((Č₊[B]).representation.comp
      (commonDecomposition ψ₊ ψ₊ rfl).projection)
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
  exact sum_continuedFactor_dualFamily hG hi hν I I' hζ n hn hζ' K hK hPK B Q K' hK' hPK' hCST
    sc hs hiB hB hnK hQK hKL hδ hδ₀ hδ₁ hK₁₀ hK₂₁ hKs hQ hQo hQK' hKP x t ht ht0 hDo hDne
    (fun y hy => mem_cFactorConvergenceRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B
      y (hDc y hy))
    (fun y hy => inv_mem_cFactorConvergenceRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK
      hζ' B y (hDc y hy))
    (fun y hy => par_mem_pairFullDomainRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B
      y (hDc y hy))
    (fun y hy => inv_par_mem_pairFullDomainRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK
      hζ' B y (hDc y hy))
    (fun y _ => twistObject_conjugate_isAdmissible hG hi hν I I' hζ n hn hζ' B hB y)
    (fun y hy => (hDi y hy).1) (fun y hy => (hDi y hy).2)
    (fun y hy => negativePar_mem_pairFullDomainRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K
      hK hζ' B y (hDc y hy))
    (fun y hy => negativePar_mem_pairFullDomainRegion_neg_of_mem_chainDomain hG hi hν I I' hζ n hn
      K hK hζ' B y (hDc y hy))
    (fun y _ => mem_fixedVectors_twistObject hG hi hν I I' hζ n hn hζ' B Q hQ x hx y)
    u c b he hb pp x₀ hpp pm hpm v

end Identity

end Langlands.HarishChandraSchwartz.WeakExpansion
