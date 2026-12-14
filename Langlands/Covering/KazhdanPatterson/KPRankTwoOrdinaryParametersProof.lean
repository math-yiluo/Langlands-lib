import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryParameters
import Langlands.AllField.Representation.Induction.BlockEquivalence
import Langlands.AllFieldBZ.LocalField.Definitions
import Langlands.AllField.Representation.Induction.BlockFactors
import Langlands.Representation.Induction.BlockFieldTransport
import Langlands.Representation.RankinSelberg.FieldTransport.LocalFieldEpsilon
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.Unramified.PrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryGeneric
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearIrreducibility
import Langlands.Covering.KazhdanPatterson.KPMeticComponentComparison
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear
open scoped NNReal

section Fields
variable {F E : Type} [Field F] [Field E] [ValuativeRel F] [ValuativeRel E]
  [TopologicalSpace F] [TopologicalSpace E] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField E] (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)

local notation "T₁" => LocalFieldData.ofInstances F
local notation "T₂" => LocalFieldData.ofInstances E

private abbrev blockFieldEquiv (r : ℕ) :
    GeneralLinear r F ≃ₜ* GeneralLinear r E :=
  GeneralLinear.fieldEquiv r e he he'

omit [ValuativeRel F] [ValuativeRel E] [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E] in
private theorem mem_parabolic_blockFieldEquiv {n : ℕ} (B : BlockShape n)
    (g : GeneralLinear n F) :
    blockFieldEquiv e he he' n g ∈ B.parabolic E ↔ g ∈ B.parabolic F := by
  change g ∈ (B.parabolic E).comap (blockFieldEquiv e he he' n).toMonoidHom ↔
    g ∈ B.parabolic F
  erw [B.parabolic_comap_fieldEquiv e he he']

private def parabolicFieldEquiv {n : ℕ} (B : BlockShape n) :
    B.parabolic F ≃* B.parabolic E := by
  exact
    { toFun := fun q => ⟨blockFieldEquiv e he he' n q,
        (mem_parabolic_blockFieldEquiv e he he' B q).mpr q.property⟩
      invFun := fun q => ⟨blockFieldEquiv e.symm he' he n q,
        (mem_parabolic_blockFieldEquiv e.symm he' he B q).mpr q.property⟩
      left_inv := fun q => Subtype.ext ((blockFieldEquiv e he he' n).symm_apply_apply q.val)
      right_inv := fun q => Subtype.ext ((blockFieldEquiv e he he' n).apply_symm_apply q.val)
      map_mul' := fun q r => Subtype.ext (map_mul (blockFieldEquiv e he he' n) q.val r.val) }

omit [ValuativeRel F] [ValuativeRel E] [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E] in
private theorem leviProjection_parabolicFieldEquiv {n : ℕ} (B : BlockShape n)
    (q : B.parabolic F) (i : Fin B.length) :
    B.leviProjection E (parabolicFieldEquiv e he he' B q) i =
      blockFieldEquiv e he he' (B.size i) (B.leviProjection F q i) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

private theorem determinantNorm_blockFieldEquiv (r : ℕ) (g : GeneralLinear r F) :
    (T₂).determinantNorm r (blockFieldEquiv e he he' r g) = (T₁).determinantNorm r g := by
  rw [← Units.val_inj, ← NNReal.coe_inj, LocalFieldData.determinantNorm_coe,
    LocalFieldData.determinantNorm_coe]
  change (T₂).normalizedAbs ↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map e.toRingHom g)) = (T₁).normalizedAbs _
  rw [Matrix.GeneralLinearGroup.map_det]
  exact LocalFieldData.normalizedAbs_of_continuous_ringEquiv (T₁) (T₂) e he he' _

private theorem parabolicHalfModulus_parabolicFieldEquiv {n : ℕ} (B : BlockShape n)
    (q : B.parabolic F) :
    (T₂).parabolicHalfModulus B (parabolicFieldEquiv e he he' B q) =
      (T₁).parabolicHalfModulus B q := by
  apply Units.ext
  simp only [LocalFieldData.parabolicHalfModulus_apply, LocalFieldData.leviHalfModulus_apply,
    LocalFieldData.leviModulus_apply, leviProjection_parabolicFieldEquiv,
    determinantNorm_blockFieldEquiv]

/-- Precomposition with the entrywise field equivalence identifies actual normalized
product induction with normalized induction of the pulled-back factors. -/
def kpNormalizedProductInducedFieldEquiv {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (V i)) :
    Representation.Equiv
      (((T₂).normalizedProductInduced B ρ).comp
        (GeneralLinear.fieldEquiv n e he he').toMonoidHom)
      ((T₁).normalizedProductInduced B
        (fun i => (ρ i).comp
          (GeneralLinear.fieldEquiv (B.size i) e he he').toMonoidHom)) := by
  letI := (T₁).generalLinearTopologicalGroup n
  letI := (T₂).generalLinearTopologicalGroup n
  apply Induction.precomposeSmoothInducedGroupEquiv (blockFieldEquiv e he he' n)
    (parabolicFieldEquiv e he he' B) (fun _ => rfl)
  intro q
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let pulled := fun i => (ρ i).comp (blockFieldEquiv e he he' (B.size i)).toMonoidHom
  change ((T₂).parabolicHalfModulus B (parabolicFieldEquiv e he he' B q) : ℂ) •
      B.blockTensor ρ (B.leviProjection E (parabolicFieldEquiv e he he' B q))
        (PiTensorProduct.tprod ℂ x) =
    ((T₁).parabolicHalfModulus B q : ℂ) •
      B.blockTensor pulled (B.leviProjection F q) (PiTensorProduct.tprod ℂ x)
  rw [parabolicHalfModulus_parabolicFieldEquiv, B.blockTensor_tprod, B.blockTensor_tprod]
  simp only [leviProjection_parabolicFieldEquiv]
  rfl

include he he' in
private theorem abs_transport (a : Fˣ) :
    kpAbsoluteValueCharacter E (Units.map e.toMonoidHom a) = kpAbsoluteValueCharacter F a := by
  apply Units.ext
  rw [kpAbsoluteValueCharacter_apply, kpAbsoluteValueCharacter_apply]
  apply congrArg Complex.ofReal
  let TF : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := T₁
  let TE : (AllFieldBZ.LocalFieldPackage.ofField E).TopologicalData := T₂
  exact (AllFieldBZ.LocalFieldPackage.TopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs
    (F := AllFieldBZ.LocalFieldPackage.ofField E) TE (e a)).trans
    ((TF.normalizedAbs_of_continuous_ringEquiv TE e he he' (a : F)).trans
    (AllFieldBZ.LocalFieldPackage.TopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs
      (F := AllFieldBZ.LocalFieldPackage.ofField F) TF (a : F)).symm)

include he he' in
/-- Transport the ratio condition and the induced representation for equal tuples. -/
theorem KPHasUnramifiedPair.transport {χ : Fin 2 → Eˣ →* ℂˣ} {μ : Fin 2 → Fˣ →* ℂˣ}
    {z : Fin 2 → ℂˣ} (hχ : KPHasUnramifiedPair χ z) (hμ : KPHasUnramifiedPair μ z) :
    (IsRankTwoNonexceptional μ → IsRankTwoNonexceptional χ) ∧
      Nonempty (Representation.Equiv
        ((rankTwoLinearPrincipal χ).comp (Matrix.GeneralLinearGroup.map e.toRingHom))
        (rankTwoLinearPrincipal μ)) := by
  have ha (i : Fin 2) (a : Fˣ) : χ i (Units.map e.toMonoidHom a) = μ i a := by
    rw [hχ, hμ]
    exact congrArg (fun k : ℤ => z i ^ k) ((T₁).ord_of_continuous_ringEquiv (T₂) e he he' a)
  constructor
  · intro hn
    constructor
    · intro heq
      apply hn.1
      apply MonoidHom.ext
      intro a
      rw [MonoidHom.div_apply, ← ha, ← ha, ← MonoidHom.div_apply, heq, abs_transport e he he']
    · intro heq
      apply hn.2
      apply MonoidHom.ext
      intro a
      rw [MonoidHom.div_apply, ← ha, ← ha, ← MonoidHom.div_apply, heq,
        MonoidHom.inv_apply, abs_transport e he he', MonoidHom.inv_apply]
  · let i := kpNormalizedProductInducedFieldEquiv e he he' (BlockShape.singletons 2)
      (V := fun _ => ℂ) (rankTwoLines χ)
    refine ⟨i.trans ((T₁).normalizedProductInducedEquiv (BlockShape.singletons 2)
      (fun j => Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) (fun g => ?_)))⟩
    apply LinearMap.ext
    intro x
    change (χ j (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map e.toRingHom g)) : ℂ) • x =
      (μ j (Matrix.GeneralLinearGroup.det g) : ℂ) • x
    rw [Matrix.GeneralLinearGroup.map_det]
    exact congrArg (fun a : ℂˣ => (a : ℂ) • x) (ha j _)

end Fields

section Spherical

open Correspondence Unramified Unramified.SphericalExistence GeneralLinear
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "T" => F.canonicalTopologicalData

private theorem abs_at_uniformizer :
    (kpAbsoluteValueCharacter F.Carrier (T).uniformizerUnit : ℂ) =
      ((T).residueCardinality : ℂ)⁻¹ := by
  rw [kpAbsoluteValueCharacter_apply, (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]
  change ((T).normalizedAbs (T).uniformizer : ℂ) = _
  rw [(T).normalizedAbs_uniformizer]
  simp

private theorem ordinary_nonexceptional (A : AutomorphicObject.{0,0} F (1 : ℕ).succPNat)
    (ψ : NontrivialAdditiveCharacter F) (z : Fin 2 → ℂˣ)
    (hg : Whittaker.IsGeneric ψ 1 A.obj.representation)
    (hs : HasSphericalHeckeSpectrum F A (Eigenvalues.ofTuple z)) :
    IsRankTwoNonexceptional (fun i => (T).unramifiedCharacter (z i)) := by
  obtain ⟨h₀, h₁⟩ := kpRankTwoGenericSpectrum p F A ψ z hg hs
  constructor
  · intro h
    apply h₁
    have he := DFunLike.congr_fun
      ((inv_div ((T).unramifiedCharacter (z 0)) ((T).unramifiedCharacter (z 1))).symm.trans
        (congrArg Inv.inv h)) (T).uniformizerUnit
    rw [MonoidHom.div_apply, (T).unramifiedCharacter_uniformizer,
      (T).unramifiedCharacter_uniformizer, MonoidHom.inv_apply, div_eq_iff_eq_mul] at he
    rw [he, Units.val_mul, Units.val_inv_eq_inv_val, abs_at_uniformizer, inv_inv]
  · intro h
    apply h₀
    have he := DFunLike.congr_fun h (T).uniformizerUnit
    rw [MonoidHom.div_apply, (T).unramifiedCharacter_uniformizer,
      (T).unramifiedCharacter_uniformizer, MonoidHom.inv_apply, div_eq_iff_eq_mul] at he
    rw [he, Units.val_mul, Units.val_inv_eq_inv_val, abs_at_uniformizer, inv_inv]

private theorem ordinary_identification (A : AutomorphicObject.{0,0} F (1 : ℕ).succPNat)
    (z : Fin 2 → ℂˣ) (hs : HasSphericalHeckeSpectrum F A (Eigenvalues.ofTuple z))
    (hi : (principalSeriesOfTuple F z).IsIrreducible) :
    Nonempty ((principalSeriesOfTuple F z).Equiv A.obj.representation) := by
  let π := principalSeriesOfTuple F z
  have ha := principalSeriesOfTuple_isAdmissible F z
  let B : AutomorphicObject.{0,0} F (1 : ℕ).succPNat := ⟨SmoothRep.of π ha.1, hi, ha⟩
  apply sphericalHeckeSpectrumDetermination p F 1 B A _ _ hs
  constructor
  · obtain ⟨f, hf, hk⟩ := exists_fixed_smoothFunction
      ((Correspondence.borelShape 1).parabolic F.Carrier) (borelInducing F z) (sphericalOpenSubgroup F 1)
      (exists_borel_mul_spherical F) (sphericalTensor 1)
      (fun b hb => borelInducing_sphericalTensor F z b hb)
    refine (Submodule.ne_bot_iff _).mpr ⟨f, hk, fun h => ?_⟩
    apply sphericalTensor_ne_zero 1
    rw [← hf, h]
    rfl
  · intro i v
    apply Subtype.ext
    exact (standardHecke_cornerAction_eq_sum F π ha.1 i v).trans
      (principalSeries_sum_labelledRep F z i v)

set_option maxHeartbeats 1300000 in
/-- The prescribed principal series, pulled back to the original field, realizes
an irreducible generic spherical representation with the given parameters. -/
theorem kpRankTwoOrdinaryLocal {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (e : F.Carrier ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    (A : AutomorphicObject.{0,0} F (1 : ℕ).succPNat) (ψ : NontrivialAdditiveCharacter F)
    (z : Fin 2 → ℂˣ) (χ : Fin 2 → Eˣ →* ℂˣ) (hχ : KPHasUnramifiedPair χ z)
    (hg : Whittaker.IsGeneric ψ 1 A.obj.representation)
    (hs : HasSphericalHeckeSpectrum F A (Eigenvalues.ofTuple z)) :
    IsRankTwoNonexceptional χ ∧ Nonempty (Representation.Equiv
      ((rankTwoLinearPrincipal χ).comp (Matrix.GeneralLinearGroup.map e.toRingHom))
        A.obj.representation) := by
  let μ := fun i => (T).unramifiedCharacter (z i)
  have hμ : KPHasUnramifiedPair μ z := fun _ _ => rfl
  have hn := ordinary_nonexceptional F A ψ z hg hs
  obtain ⟨h, ⟨i⟩⟩ := KPHasUnramifiedPair.transport e he he' hχ hμ
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have hi := rankTwoLinearPrincipal_irreducible μ (fun j => (T).isOpen_ker_unramifiedCharacter (z j)) hn
  obtain ⟨j⟩ := ordinary_identification F A z hs hi
  exact ⟨h hn, ⟨i.trans j⟩⟩

end Spherical

open Filter Langlands.Global Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity Langlands.HarmonicAnalysis
open CompletionPadic

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
  LocalRealization.localRealizationSpaceAddCommGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

set_option maxHeartbeats 1500000 in
/-- The assertion holds at every place in the domain of the supplied system. -/
theorem kpRankTwoOrdinaryParametersAt (S : CuspidalOperatorRealization K 1)
    (P : CuspidalSpectralPresentation.{0,0} S) (v : Global.FinitePlace K) (hv : v ∉ P.exceptional)
    (e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : Continuous e ∧ Continuous e.symm)
    (z : Fin 2 → ℂˣ) (χ : Fin 2 → (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ)
    (hχ : KPHasUnramifiedPair χ z)
    (hz : (Eigenvalues.ofTuple z).eulerPolynomial = P.spectralSystem.eulerPolynomial v hv) :
    IsRankTwoNonexceptional χ ∧ IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp (rankTwoLinearPrincipal χ) (Matrix.GeneralLinearGroup.map e.toRingHom)) := by
  let L := P.localComponent v
  have hI : L.IsIrreducible :=
    (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.irreducible v hv)
  have hA : L.IsAdmissible :=
    (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.admissible v hv)
  let A := L.padicObject hI hA
  have hO : HasSphericalHeckeSpectrum (padicField v) A (Eigenvalues.ofTuple z) := by
    rw [show Eigenvalues.ofTuple z = P.spectralSystem.eigenvalues v hv from
      Eigenvalues.eulerPolynomial_injective hz]
    exact (hasSphericalHeckeSpectrumClass_classOf _ A _).mp
      ((L.hasSphericalHeckeSpectrumClass_iff hI hA _).mpr (P.hasSpectrum v hv))
  have hne : CuspidalWhittaker.localCharacter K v ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := CuspidalWhittaker.exists_localCharacter_ne_one K v
    exact ht (by rw [h, AddChar.one_apply])
  obtain ⟨ℓ, hℓ, heq⟩ := CuspidalWhittaker.exists_localWhittakerFunctional L
    (P.localComponent_isCuspidal v) (P.localComponent_ne_bot v)
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists (padicField v) (padicField v).canonicalTopologicalData
  have hg := L.isGeneric_of_integerTrivial_character hI hA
    (CuspidalWhittaker.localCharacter K v) hne
    (fun _ hx => CuspidalWhittaker.localCharacter_eq_one K hx) ℓ hℓ heq ψ
  let cont (t : TopologicalSpace (FiniteCompletion K v)) : Prop :=
    letI := t
    Continuous e ∧ Continuous e.symm
  have he' := (congrArg cont (completion_topology_eq v)).mp he
  obtain ⟨hn, ⟨i⟩⟩ := kpRankTwoOrdinaryLocal (padicField v) e he'.1 he'.2 A ψ z χ hχ hg hO
  refine ⟨hn, componentWitness_of_surjection i.toIntertwiningMap i.surjective
    ⟨?_, P.localComponent_isotypicPart_eq_top v⟩⟩
  let j := S.realization.localSubspaceInclusion v L (P.localComponent_le_full v)
  refine ⟨j, fun hj => ?_⟩
  obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_ne_zero_of_ne_bot L (P.localComponent_ne_bot v)
  apply hx
  apply S.realization.localSubspaceInclusion_injective v L (P.localComponent_le_full v)
  change j.toLinearMap x = j.toLinearMap 0
  rw [hj]
  rfl

set_option maxHeartbeats 1000000 in
theorem kpRankTwoOrdinaryParameters : KPRankTwoOrdinaryParametersStatement := by
  intro K _ _ _ S t ht e he _
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S t).mp ht
  exact Eventually.of_forall fun v hv => kpRankTwoOrdinaryParametersAt S P v hv (e v) (he v)

end Langlands.KazhdanPatterson
