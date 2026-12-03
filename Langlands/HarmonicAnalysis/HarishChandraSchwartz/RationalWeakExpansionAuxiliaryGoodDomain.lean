import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryGoodSet
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryContinuedIdentity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorBaseChange

/-! # The hypotheses of the auxiliary dual identity at the points of the chain domain

For an irreducible representation `B` of `M_I(F)`, square integrable modulo `C_M`, both
irreducibility hypotheses of `sum_continuedFactor_dualFamily` hold on a dense open set of
parameters. Its convergence hypotheses hold at every parameter `y` such that `θ_s(y)` lies in the
convergence domain `chainDomain` of the four standard integrals of the test-vector chain, and its
admissibility and invariance hypotheses hold at every parameter. -/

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

local instance auxiliaryGoodDomainAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryGoodDomainLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryGoodDomainLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryGoodDomainLeviFiniteType (J : Set (characterLattice T)) :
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

local instance auxiliaryGoodDomainPointTopology : TopologicalSpace (rationalPoints M₀) :=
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

/-! ### Irreducibility on a dense open set -/

section FactorIrreducible

attribute [local instance] ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable
  ActualCommonLeviV3.leviBorel

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "Eα" => factorParameterIso hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "fα" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψα)
set_option hygiene false in
local notation "parα" => rationalUnramifiedParameterHomeomorph (Eα).symm
set_option hygiene false in
local notation "Aα(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B

variable [(CM).Normal] [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mq₀ : Measure (𝐌 ⧸ CM)) [mq₀.IsHaarMeasure]

set_option hygiene false in
local notation "gd" => factorGenericData hG hi hν I I' hζ n hn K hK hPK sc hs α hα mq₀

/-- Both normalized inductions are irreducible on the generic locus of `factorGenericData`. -/
theorem factorGenericData_irreducible (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) (z : unramifiedCharacters (normCharacters ψα))
    (hz : z ∈ genericLocus ψα hG K hK θs hθψ fθ ψα rfl fα Aα(B) (gd B hq hiB).forward
      (gd B hq hiB).reverse) :
    ((normalizedInductionFunctor (commonDecomposition ψα θs hθψ) (radical_isClosed θs)).obj
        (twistObject ψα z Aα(B))).IsIrreducible ∧
      ((normalizedInductionFunctor (commonDecomposition ψα ψα rfl) (radical_isClosed ψα)).obj
        (twistObject ψα z Aα(B))).IsIrreducible :=
  (gd B hq hiB).irreducible ⟨z, hz⟩

/-- The auxiliary parameter homeomorphism is the parameter transport. -/
theorem factorParameterHomeomorph_apply (y : unramifiedCharacters ν₀) :
    (parα y : unramifiedCharacters (normCharacters ψα)) =
      rationalUnramifiedCharacterTransport (Eα).symm y :=
  rfl

/-- The generic locus of `factorGenericData` contains the image of a dense open set. -/
theorem exists_dense_factorGeneric (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) :
    ∃ O : Set (unramifiedCharacters ν₀), IsOpen O ∧ Dense O ∧ ∀ y ∈ O,
      parα y ∈ genericLocus ψα hG K hK θs hθψ fθ ψα rfl fα Aα(B) (gd B hq hiB).forward
        (gd B hq hiB).reverse := by
  obtain ⟨O', hO'o, -, hO'D, hO'd, -⟩ := (gd B hq hiB).hasDense.2.2.2
  exact ⟨parα ⁻¹' O', hO'o.preimage (parα).continuous, hO'd.preimage (parα).isOpenMap,
    fun y hy => hO'D (Set.mem_preimage.mp hy)⟩

include hK hPK hs in
/-- **A dense open set of irreducible inductions.** For `B` irreducible and square integrable
modulo `C_M`, the parameters `y` of `M_I` at which both normalized inductions of the twist of `ⁿB`
by the auxiliary parameter of `y` (from `P(θ_s)` and from `P(ψ_α)`) are irreducible contain a
dense open set: the preimage of the open dense part of the generic locus of
`genericComparisonDataOfSquareIntegrable`. -/
theorem exists_dense_factorIrreducible (B : SmoothRep.{0, u, uV} ℂ 𝐌)
    (hq : IsSquareIntegrableModCentralSubgroup CM hCM B.representation mq₀)
    (hiB : B.IsIrreducible) :
    ∃ O : Set (unramifiedCharacters ν₀), IsOpen O ∧ Dense O ∧ ∀ y ∈ O,
      ((normalizedInductionFunctor (commonDecomposition ψα θs hθψ) (radical_isClosed θs)).obj
        (twistObject ψα (rationalUnramifiedCharacterTransport (Eα).symm y)
          (conjugateRep hG hi hν I I' hζ n hn α hα B))).IsIrreducible ∧
      ((normalizedInductionFunctor (commonDecomposition ψα ψα rfl) (radical_isClosed ψα)).obj
        (twistObject ψα (rationalUnramifiedCharacterTransport (Eα).symm y)
          (conjugateRep hG hi hν I I' hζ n hn α hα B))).IsIrreducible := by
  obtain ⟨O, hOo, hOd, hO⟩ := exists_dense_factorGeneric hG hi hν I I' hζ n hn K hK hPK sc hs α hα
    mq₀ B hq hiB
  refine ⟨O, hOo, hOd, fun y hy => ?_⟩
  have h := factorGenericData_irreducible hG hi hν I I' hζ n hn K hK hPK sc hs α hα mq₀ B hq hiB
    (parα y) (hO y hy)
  rw [factorParameterHomeomorph_apply hG hi hν I I' hζ n hn α hα y] at h
  exact h

end FactorIrreducible


/-! ### The characters of the theta parameters on the auxiliary Levi subgroups -/

section ThetaParameter

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "Eα" => factorParameterIso hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "θT" => thetaCharacterTransport hG hi hν I hζ n

set_option hygiene false in
local notation "θL" => thetaLeviConjugation hG hi hν I hζ n

/-- The character of `θ_s(y)` on the Levi of `θ_s` agrees, at common points, with the character of
the auxiliary parameter of `y` on the Levi of `ψ_α`: both are `m ↦ y(n⁻¹ m n)`. -/
theorem thetaParameter_apply_eq (y : unramifiedCharacters ν₀)
    (m : DynamicOppositeStandardIntertwining.levi θs)
    (m' : DynamicOppositeStandardIntertwining.levi ψα) (hm : (m : rationalPoints G) = m') :
    (parameterTransport θs (θT (Φ y))).val m =
      (parameterTransport ψα (rationalUnramifiedCharacterTransport (Eα).symm y)).val m' := by
  have h1 : (parameterTransport θs (θT (Φ y))).val m = (Φ y).val ((θL).symm m) :=
    parameterTransport_thetaCharacterTransport hG hi hν I hζ n (Φ y) m
  have h2 := factorParameterTransport_apply hG hi hν I I' hζ n hn α hα y m'
  have h3 : (θL).symm m = conjugationEquiv (n : rationalPoints G)
      (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn α hα) m' := by
    apply Subtype.ext
    rw [thetaLeviConjugation_symm_apply_coe, conjugationEquiv_apply, hm]
  exact h1.trans ((congrArg (Φ y).val h3).trans h2.symm)

/-- The inverse of the character of `θ_s(y)` on the Levi of `θ_s` agrees, at common points, with
the inverse of the character of the auxiliary parameter of `y` on the Levi of `ψ_α`. -/
theorem thetaParameter_inv_apply_eq (y : unramifiedCharacters ν₀)
    (m : DynamicOppositeStandardIntertwining.levi θs)
    (m' : DynamicOppositeStandardIntertwining.levi ψα) (hm : (m : rationalPoints G) = m') :
    (parameterTransport θs (θT (Φ y))⁻¹).val m =
      (parameterTransport ψα (rationalUnramifiedCharacterTransport (Eα).symm y)⁻¹).val m' := by
  rw [map_inv, map_inv]
  change ((parameterTransport θs (θT (Φ y))).val m)⁻¹ =
    ((parameterTransport ψα (rationalUnramifiedCharacterTransport (Eα).symm y)).val m')⁻¹
  exact congrArg Inv.inv (thetaParameter_apply_eq hG hi hν I I' hζ n hn α hα y m m' hm)

end ThetaParameter

/-! ### The hypotheses of the dual identity at the points of the chain domain -/

section Good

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
local notation "e₊" => conjugationEquiv (n : rationalPoints G)
  (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn ζ' a₊)
set_option hygiene false in
local notation "e₋" => conjugationEquiv (n : rationalPoints G)
  (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn (-ζ') a₋)
set_option hygiene false in
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm
set_option hygiene false in
local notation "θL" => thetaLeviConjugation hG hi hν I hζ n
set_option hygiene false in
local notation "θT" => thetaCharacterTransport hG hi hν I hζ n
set_option hygiene false in
local notation "CD(" B ")" => chainDomain hG hi hν I I' hζ hζ' n hn K hK
  (thetaConjugateRep hG hi hν I hζ n B) (thetaConjugateRep hG hi hν I hζ n (B).contragredient)
set_option hygiene false in
local notation "hMp" => levi_eq_of_centralizer_eq θs ψ₊ ψ₊ c₊ rfl
set_option hygiene false in
local notation "hMm" => levi_eq_of_centralizer_eq θs ψ₋ ψ₊ c₊ (c₊.trans c₋.symm)

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

/-- At a point of the chain domain, the character `Φ y` on the standard Levi points lies in the
joint convergence domain of the c-family by the first two conditions of `chainDomain`. -/
theorem mem_cDomain_of_mem_chainDomain (y : unramifiedCharacters ν₀) (hc : θT (Φ y) ∈ CD(B)) :
    Φ y ∈ cDomain hG hi hν I I' hζ hζ' n hn K hK B :=
  mem_cDomain_of_mem_pairFullDomainRegion hG hi hν I I' hζ hζ' n hn K hK B (Φ y) hc.1 hc.2.1

/-- At a point of the chain domain, the positive c-factor converges. -/
theorem mem_cFactorConvergenceRegion_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    y ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' a₊ K hK B :=
  (mem_cDomain_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B y hc).1

/-- At a point of the chain domain, the negative c-factor converges at `y⁻¹` on the smooth
dual. -/
theorem inv_mem_cFactorConvergenceRegion_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    y⁻¹ ∈ cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') a₋ K hK B.contragredient :=
  cFactorDualConvergence hG hi hν I I' hζ hζ' n hn K hK B y
    (mem_cDomain_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B y hc)

/-- At a point of the chain domain, the forward integral from `P(θ_s)` to `P(ψ₊)` converges at
the auxiliary parameter of `y` in base `ψ₊`. -/
theorem par_mem_pairFullDomainRegion_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    par₊ y ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B) := by
  have h := Set.mem_preimage.mp
    ((cFactorConvergenceRegion_eq hG hi hν I I' hζ n hn ζ' a₊ K hK B).subset
      (mem_cFactorConvergenceRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B y hc))
  rw [factorParameterHomeomorph_apply hG hi hν I I' hζ n hn ζ' a₊ y] at h
  exact h

/-- The identity on functionals intertwines the conjugate of `B^∨` on the Levi of `θ_s` with the
smooth dual of the conjugate of `B` on the Levi of `ψ₊`. -/
theorem smoothDualPullbackEquiv_thetaConjugate_apply (m : DynamicOppositeStandardIntertwining.levi θs)
    (v : SmoothDual B.representation) :
    Plancherel.smoothDualPullbackEquiv e₊ B
        ((thetaConjugateRep hG hi hν I hζ n B.contragredient).representation m v) =
      (Č₊[B]).representation ⟨m, hMp ▸ m.2⟩ (Plancherel.smoothDualPullbackEquiv e₊ B v) := by
  have hm : ((θL).symm m)⁻¹ = e₊ (⟨m, hMp ▸ m.2⟩ : DynamicOppositeStandardIntertwining.levi ψ₊)⁻¹ := by
    apply Subtype.ext
    simp only [InvMemClass.coe_inv, thetaLeviConjugation_symm_apply_coe, conjugationEquiv_apply,
      mul_inv_rev, inv_inv, mul_assoc]
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  exact congrArg (fun x => v.val (B.representation x w)) hm

/-- At a point of the chain domain, the reverse integral from `P(ψ₊)` to `P(θ_s)` on the smooth
dual of `ⁿB` converges at the inverse auxiliary parameter in base `ψ₊` (the third condition of
`chainDomain`, moved from base `θ_s`). -/
theorem inv_par_mem_pairFullDomainRegion_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    (par₊ y)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B] :=
  mem_pairFullDomainRegion_of_base_eq θs ψ₊ K hK ψ₊ θs c₊ rfl
    (thetaConjugateRep hG hi hν I hζ n B.contragredient) Č₊[B]
    (Plancherel.smoothDualPullbackEquiv e₊ B).toLinearMap
    (smoothDualPullbackEquiv_thetaConjugate_apply hG hi hν I I' hζ n hn hζ' B)
    (Plancherel.smoothDualPullbackEquiv e₊ B).bijective
    (fun m => thetaParameter_inv_apply_eq hG hi hν I I' hζ n hn ζ' a₊ y m ⟨m, hMp ▸ m.2⟩ rfl)
    hc.2.2.1

/-- At a point of the chain domain, the reverse integral from `P(ψ₊)` to `P(θ_s)` on `ⁿ(B^∨)`
converges at the auxiliary parameter of `y⁻¹` in base `ψ₋`. -/
theorem negativePar_mem_pairFullDomainRegion_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    par₋ y⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B] :=
  dualFactor_mem_pairFullDomainRegion hG hi hν I I' hζ n hn hζ' K hK B y
    (inv_par_mem_pairFullDomainRegion_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B y hc)

/-- At a point of the chain domain, the integral from `P(ψ₊)` to `P(ψ₋)` on the smooth dual of
`ⁿB` converges at the inverse auxiliary parameter in base `ψ₊` (the fourth condition of
`chainDomain`, moved from base `θ_s`). -/
theorem inv_par_mem_pairFullDomainRegion_neg_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    (par₊ y)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl ψ₋ Č₊[B] :=
  mem_pairFullDomainRegion_of_base_eq θs ψ₊ K hK ψ₊ ψ₋ c₊ rfl
    (thetaConjugateRep hG hi hν I hζ n B.contragredient) Č₊[B]
    (Plancherel.smoothDualPullbackEquiv e₊ B).toLinearMap
    (smoothDualPullbackEquiv_thetaConjugate_apply hG hi hν I I' hζ n hn hζ' B)
    (Plancherel.smoothDualPullbackEquiv e₊ B).bijective
    (fun m => thetaParameter_inv_apply_eq hG hi hν I I' hζ n hn ζ' a₊ y m ⟨m, hMp ▸ m.2⟩ rfl)
    hc.2.2.2

/-- At a point of the chain domain, the integral from `P(ψ₊)` to `P(ψ₋)` on `ⁿ(B^∨)` converges at
the auxiliary parameter of `y⁻¹` in base `ψ₋`: the previous membership moved from base `ψ₊` to base
`ψ₋` by `dualConjugateLinearEquiv`. -/
theorem negativePar_mem_pairFullDomainRegion_neg_of_mem_chainDomain (y : unramifiedCharacters ν₀)
    (hc : θT (Φ y) ∈ CD(B)) :
    par₋ y⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) ψ₋ Č₋[B] :=
  mem_pairFullDomainRegion_of_base_eq ψ₊ ψ₋ K hK ψ₊ ψ₋ rfl (c₊.trans c₋.symm) Č₊[B] Č₋[B]
    (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).toLinearMap
    (dualConjugateLinearEquiv_intertwines hG hi hν I I' hζ n hn hζ' B)
    (dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ' B).bijective
    (dualFactor_parameterTransport_eq hG hi hν I I' hζ n hn hζ' y)
    (inv_par_mem_pairFullDomainRegion_neg_of_mem_chainDomain hG hi hν I I' hζ n hn K hK hζ' B y hc)

/-- Every unramified twist of the conjugate of an admissible representation is admissible. -/
theorem twistObject_conjugate_isAdmissible (hB : B.IsAdmissible) (y : unramifiedCharacters ν₀) :
    (twistObject ψ₊ (par₊ y) A₊(B)).IsAdmissible :=
  (SmoothRep.isAdmissible_twist_iff _ _ _).mpr
    (isAdmissible_comp_continuousMulEquiv B.representation e₊ hB)

/-- For a compact open subgroup `Q`, a smooth dual vector fixed by `P(ψ₊) ∩ Q` through the Levi
projection is fixed for the normalized inflated action of the smooth dual twisted by the
inverse auxiliary parameter `(par₊ y)⁻¹`. -/
theorem mem_fixedVectors_twistObject (Q : OpenSubgroup (rationalPoints G))
    (hQ : IsCompact (Q : Set (rationalPoints G))) (x : Č₊[B])
    (hx : x ∈ fixedVectors ((Č₊[B]).representation.comp
      (commonDecomposition ψ₊ ψ₊ rfl).projection)
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup)
    (y : unramifiedCharacters ν₀) :
    x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (twistObject ψ₊ (par₊ y)⁻¹ Č₊[B]))
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup :=
  mem_fixedVectors_twist (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ₊) Q hQ
    (commonProjection_continuous ψ₊ ψ₊ rfl) (leviNormCharacters ψ₊)
    (DynamicInducedOrbit.leviNormCharacters_continuous ψ₊) Č₊[B] subset_rfl hx
    (parameterTransport ψ₊ (par₊ y)⁻¹)

end Good

end Langlands.HarishChandraSchwartz.WeakExpansion
