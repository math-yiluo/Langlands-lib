import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorCompact

/-! # The compact translation of a c-integral at a representative in `K`

`cFactorCompactTranslation` moves a compact-picture section of `Ind_P^G(B)` to a compact-picture
section of the induction from `s·P` of the conjugate `ⁿB`, by left translation by the
representative `n`. When `n` lies in `K`, this is the left translate `k ↦ v(n⁻¹ k)` of the section
on `K`, with no dependence on the twist. It is then bijective, and it preserves the compact
pairings with the duals. -/

noncomputable section

set_option maxHeartbeats 1200000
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
open StandardIntertwining UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance factorTranslationAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance factorTranslationLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance factorTranslationLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance factorTranslationLeviFiniteType (J : Set (characterLattice T)) :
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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
local instance factorTranslationPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "hθ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "pM" => isClosed_standardParabolicPoints_rootSet hG hi hν I
set_option hygiene false in
local notation "fM" =>
  factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK)
set_option hygiene false in
local notation "rM" => continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "d₀" => commonDecomposition ψα θs hθ
set_option hygiene false in
local notation "A(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "Lc" => cFactorCompactTranslation hG hi hν I I' hζ n hn α hα K hK hPK

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

set_option hygiene false in
local notation "κM(" z ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM
  (continuous_leviRationalNormCharacters i ν I) rM (Φ z) B
set_option hygiene false in
local notation "u₀" => radical_isClosed θs
set_option hygiene false in
local notation "f₀" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "par" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "κ₀(" z ")" => compactEquiv ψα hG K hK θs hθ f₀ (par z) (A(B))
set_option hygiene false in
local notation "Bz(" z ")" =>
  (B).twist (Φ z).val.toMonoidHom (unramifiedCharacter_isOpen_ker νM (Φ z))
set_option hygiene false in
local notation "CConj(" z ")" => A(Bz(z))
set_option hygiene false in
local notation "eqv(" z ")" => factorConjugateTwistEquiv hG hi hν I I' hζ n hn α hα B z
set_option hygiene false in
local notation "e₀(" z ")" => inducedLeviLinearEquiv d₀ u₀ (eqv(z))
set_option hygiene false in
local notation "origEta₀(" z ")" =>
  normalizedInductionLeviEquiv d₀ u₀ (radical_unimodular θs hG) (CConj(z))
set_option hygiene false in
local notation "T(" z ")" => factorTranslation hG hi hν I I' hζ n hn α hα (Bz(z))

/-- The point `n⁻¹ k` of `K`, for a representative `n ∈ K`. -/
def representativeTranslate (hnK : (n : rationalPoints G) ∈ K) (k : K) : K :=
  ⟨(n : rationalPoints G)⁻¹ * k, K.mul_mem (K.inv_mem hnK) k.2⟩

include hG hi hν hζ hn hα in
/-- The left translate by `n` of a section `f` of the normalized induction `Ind_P^G(B ⊗ z)`,
after the Levi normalization and the coefficient identification, is `x ↦ f(n⁻¹ x)`. -/
theorem factorTranslatedSection_eval (z : unramifiedCharacters ν₀)
    (f : (normalizedInductionFunctor dM uM).obj (Bz(z))) (x : rationalPoints G) :
    Induction.eval _ _ ((e₀(z)) ((origEta₀(z)) ((T(z)) f))) x =
      Induction.eval _ _ f ((n : rationalPoints G)⁻¹ * x) :=
  rfl

include hG hi hν hζ hn hα in
/-- The compact translation is the composite of the inverse compact picture, the left translation
by `n`, the Levi normalization, the coefficient identification and the compact picture. -/
theorem cFactorCompactTranslation_apply (z : unramifiedCharacters ν₀)
    (v : CompactInductionPicture dM K B) :
    Lc B z v = (κ₀(z)) ((e₀(z)) ((origEta₀(z)) ((T(z)) ((κM(z)).symm v)))) :=
  rfl

include hG hi hν hζ hn hα in
/-- **The compact translation at a representative in `K`.** If `n ∈ K`, then for every twist `z`
the compact translation of a compact-picture section `v` of `Ind_P^G(B)` is the left translate
`k ↦ v(n⁻¹ k)` on `K`. -/
theorem cFactorCompactTranslation_eval_of_mem (hnK : (n : rationalPoints G) ∈ K)
    (z : unramifiedCharacters ν₀) (v : CompactInductionPicture dM K B) (k : K) :
    Induction.eval _ _ (Lc B z v) k = Induction.eval _ _ v (representativeTranslate n K hnK k) := by
  rw [cFactorCompactTranslation_apply hG hi hν I I' hζ n hn α hα K hK hPK B z v]
  refine (compactEquiv_eval ψα hG K hK θs hθ f₀ (par z) (A(B)) _ k).trans ?_
  refine (factorTranslatedSection_eval hG hi hν I I' hζ n hn α hα B z _ _).trans ?_
  have h := unramifiedNormalizedInductionCompactEquiv_symm_mul dM K uM pM hK fM νM
    (continuous_leviRationalNormCharacters i ν I) rM (Φ z) B v 1
    (representativeTranslate n K hnK k)
  simp only [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at h
  exact h

include hG hi hν hζ hn hα in
/-- The compact translation is bijective: it is a composite of linear equivalences (the inverse
compact picture of `Ind_P^G(B ⊗ z)`, left translation by `n`, the Levi normalization, the
coefficient identification and the compact picture of the induction from `s·P`). -/
theorem cFactorCompactTranslation_bijective (z : unramifiedCharacters ν₀) :
    Function.Bijective (Lc B z) := by
  have h : ⇑(Lc B z) = ⇑((κM(z)).symm.toLinearEquiv.trans ((T(z)).toLinearEquiv.trans
      ((origEta₀(z)).toLinearEquiv.trans ((e₀(z)).trans (κ₀(z)))))) := rfl
  rw [h]
  exact LinearEquiv.bijective _

attribute [local instance] ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

include hG hi hν hζ hn hα in
/-- **The compact translation preserves the compact pairings.** Let `n ∈ K`, let `s` be a
compact-picture section of `Ind_P^G(B)`, `v̌` one of `Ind_P^G(B^∨)`, and `u` a compact-picture
section of the induction from `s·P` of the dual of `ⁿB` with `u(k) = v̌(n⁻¹ k)` as functionals on
`B` for every `k ∈ K`. Then `⟨Lc s, u⟩_K = ⟨s, v̌⟩_K`. -/
theorem compactPictureDualPairing_cFactorCompactTranslation (hnK : (n : rationalPoints G) ∈ K)
    (z : unramifiedCharacters ν₀) (s : CompactInductionPicture dM K B)
    (u : CompactInductionPicture d₀ K (A(B)).contragredient)
    (v : CompactInductionPicture dM K B.contragredient)
    (hu : ∀ (k : K) (x : B), (Induction.eval _ _ u k).val x =
      (Induction.eval _ _ v (representativeTranslate n K hnK k)).val x) :
    compactPictureDualPairing d₀ K hK (A(B)) (Lc B z s) u =
      compactPictureDualPairing dM K hK B s v := by
  let g : K := ⟨(n : rationalPoints G)⁻¹, K.inv_mem hnK⟩
  let _ : BorelSpace K := inferInstanceAs (BorelSpace (K : Subgroup (rationalPoints G)))
  let _ : ContinuousMul K := inferInstanceAs (ContinuousMul (K : Subgroup (rationalPoints G)))
  let _ : MeasurableMul K :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  unfold compactPictureDualPairing
  conv_rhs => rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hk := cFactorCompactTranslation_eval_of_mem hG hi hν I I' hζ n hn α hα K hK hPK B hnK z s k
  have h1 := hu k (Induction.eval _ _ s (representativeTranslate n K hnK k))
  refine Eq.trans ?_ (h1.trans ?_)
  · exact congrArg (fun x : B => (Induction.eval _ _ u k).val x) hk
  · rfl

end Langlands.HarishChandraSchwartz.WeakExpansion
