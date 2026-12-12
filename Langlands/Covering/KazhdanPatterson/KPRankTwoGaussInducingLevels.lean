import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussCharacterLevels
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussGenuineCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussInducingCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof

/-! # Finite-level triviality of the rank-two Gauss inducing character -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum KTheory Langlands.Global
open Langlands.Global.CompletionPadic WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open KPRankTwoGaussHecke KPRankTwoWhittakerExtension
open Langlands.Covering.GenuineAutomorphic
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped NumberField NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "M" => kpPowerCenterPreimage D 0
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private theorem localEmbedding_mem_gaussTameBox (v : FinitePlace K) (hv : v ∉ S)
    (z : ((D).localCocycle (.inl v)).Extension) (hz : z ∈ (D).liftedLevel (.inl v)) :
    letI := Classical.decEq V
    (D).localEmbedding (.inl v) z ∈ C.gaussTameBox S := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  unfold gaussTameBox
  refine ⟨RestrictedProduct.mulSingle (D).liftedLevel (.inl v) z, ?_, rfl⟩
  intro w
  by_cases hw : w = .inl v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same]
    unfold kpExceptionalBoxFamily
    split
    · rename_i h
      let _ : DecidableEq V := instDecidableEqSum
      change (Sum.inl v : V) ∈ S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (InfinitePlace K)).map ⟨Sum.inr, Sum.inr_injective⟩ at h
      simp [hv] at h
    · simpa using hz
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact Subgroup.one_mem _

variable [IsPrincipalIdealRing R[K, S]]
  {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}

/-- The Gauss inducing twist of a character trivial on the tame box is trivial on the
    intersection of the power center with each single-place lifted level outside `S`. -/
theorem gaussInducingCharacter_tame (hχ : φ.IsHeckeExtension χ) {κ : M →* ℂˣ}
    (hκ : ∀ m : M, m.val ∈ C.gaussTameBox S → κ m = 1)
    (v : FinitePlace K) (hv : v ∉ S) (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (z : ((D).localCocycle (.inl v)).Extension) (hz : z ∈ (D).liftedLevel (.inl v)) :
    letI := Classical.decEq V
    ∀ h : (D).localEmbedding (.inl v) z ∈ M,
      kpRankTwoGaussInducingCharacter D hχ κ ⟨(D).localEmbedding (.inl v) z, h⟩ = 1 := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  intro h
  let m : M := ⟨(D).localEmbedding (.inl v) z, h⟩
  have hp := mem_localPowerTorus_of_mem D _ h
    (RestrictedProduct.mulSingle (D).liftedLevel (.inl v) z) rfl (.inl v)
  rw [RestrictedProduct.mulSingle_eq_same] at hp
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hp
  change diagonalMatrixUnits (F (.inl v)) (a ^ n) = z.right at ha
  have hd : z.right = diagonalUnits (a ^ n) :=
    ha.symm.trans (diagonalMatrixUnits_eq_diagonalUnits _)
  let e : F (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
  let b (i : Fin 2) : (FiniteCompletion K v)ˣ := Units.map e.toMonoidHom (a i)
  have hmap (i : Fin 2) : b i ^ n = Units.map e.toMonoidHom ((a ^ n) i) := by
    rw [Pi.pow_apply, map_pow]
  let t (i : Fin 2) : Ideles K := finiteIdeleInclusion K v (b i ^ n)
  have ht : kpNumberFieldAdelicProjection D m = diagonalMatrixUnits (Adeles K) t := by
    calc
      _ = diagonalMatrixUnits (Adeles K) (fun i => kpPlaceIdeleInclusion (.inl v) ((a ^ n) i)) := by
        change kpNumberFieldAdelicProjection D ((D).localEmbedding (.inl v) z) = _
        convert kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits D (.inl v) z (a ^ n) hd
          using 5
      _ = _ := by
        congr 1
        funext i
        rw [kpPlaceIdeleInclusion_inl]
        change finiteIdeleInclusion K v (Units.map e.toMonoidHom ((a ^ n) i)) = t i
        rw [← hmap]
  have htcoord := kpRankTwoPowerCoordinates_eq D (m := m) ht
  have hint := ((D).mem_liftedLevel_iff (.inl v) z).mp hz |>.2
  change z.right ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) 2 (.inl v) at hint
  rw [hd, adelicTameLinearLevel, ite_eq_left htame, GeneralLinearGroup.mem_integralSubgroup,
    ← map_inv] at hint
  have hintVal {x : F (.inl v)} (hx : x ∈ O (.inl v)) :
      Valued.v (e x) ≤ 1 := by
    apply (mem_adicCompletionIntegers (𝓞 K) K v).mp
    exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
      ((finitePlaceCompletion_mem_integers_iff_norm_le_one (NumberField.HeightOneSpectrum.adicAbv K v)
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
        (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)).mpr hx
  have hval (i : Fin 2) : Valued.v (b i ^ n : (FiniteCompletion K v)ˣ).val = 1 := by
    apply valued_eq_one_of_units
    · have h₁ : ((a ^ n) i : F (.inl v)) ∈ O (.inl v) := by
        simpa only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq]
          using hint.1 i i
      rw [hmap]
      exact hintVal h₁
    · have h₂ : (((a ^ n)⁻¹ i) : F (.inl v)) ∈ O (.inl v) := by
        simpa only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq]
          using hint.2 i i
      rw [hmap, ← map_inv]
      exact hintVal h₂
  have habs (i : Fin 2) : ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) = 1 := by
    rw [show t i = finiteIdeleInclusion K v (b i ^ n) from rfl,
      IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
    exact Valued.toNormedField.norm_eq_one_iff.mpr (hval i)
  let x := kpRankTwoPowerIdeleCoordinate D 0 m
  have hx : x.val = t 0 := by
    rw [kpRankTwoPowerIdeleCoordinate_val, htcoord]
  have hxInt : x.val ∈ sIntegralIdeles S := by
    rw [hx]
    exact finiteIdeleInclusion_mem_sIntegralIdeles S v (b 0 ^ n) (fun _ => hval 0)
  have hxPower : x = toPowerIdele K n (finiteIdeleInclusion K v (b 0)) := Subtype.ext (by
    rw [hx]
    exact map_pow (finiteIdeleInclusion K v) (b 0) n)
  have hθ : powerIdeleCharacter (NeZero.ne n) hχ x = 1 := by
    rw [powerIdeleCharacter_of_mem (NeZero.ne n) hχ hxInt, hxPower,
      powerIdeleLocalComponents_toPowerIdele, powComponents_finiteIdeleInclusion_of_not_mem S n v hv,
      map_one]
  have hκm := hκ m (C.localEmbedding_mem_gaussTameBox v hv z hz)
  change kpRankTwoGaussInducingCharacter D hχ κ m = 1
  apply Units.ext
  rw [kpRankTwoGaussInducingCharacter_apply, hκm, hθ, Units.val_one, inv_one, mul_one, one_mul, htcoord]
  simp [borelHeightCharacter, habs]

/-- The deep Kubota levels at `S`, together with the tame levels away from `S`, give
    finite-level triviality for the Gauss inducing twist. -/
theorem exists_trivialOnGaussInducingLevels_depth (hχ : φ.IsHeckeExtension χ) {κ : M →* ℂˣ}
    (hκ : ∀ m : M, m.val ∈ C.gaussTameBox S → κ m = 1)
    (hω : letI := C.localTopology; letI := (D).adelicTopology
      Continuous (kpRankTwoGaussInducingCharacter D hχ κ)) :
    ∃ m : FinitePlace K → ℕ, ∀ (L : KPRankTwoWhittakerLevels D S)
      {u : ∀ v : FinitePlace K, Multiplicative (F (.inl v)) →* ((D).localCocycle (.inl v)).Extension}
      {w : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension},
      IsKPRankTwoKubotaLevel D L u w →
      (∀ v : {v : FinitePlace K // v ∈ S}, ∃ e ≥ m v.val,
        L.idealAt v = kpRankTwoGaussLocalIdeal v.val e) →
      IsTrivialOnKPRankTwoWhittakerLevels D L (kpRankTwoGaussInducingCharacter D hχ κ) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨m, hm⟩ := C.exists_trivialOnKubotaLevel_depth _ hω
  refine ⟨m, fun L u w hKubota hI v z hz => ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨e, he, hlevel⟩ := hI ⟨v, hv⟩
    have hsplit : z.val ∈ (L.splitAt ⟨v, hv⟩).range := by
      simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv] using z.property
    exact hm L hKubota ⟨v, hv⟩ e he hlevel z.val hsplit hz
  · have hlift : z.val ∈ (D).liftedLevel (.inl v) := by
      simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv] using z.property
    exact C.gaussInducingCharacter_tame hχ hκ v hv (L.tameAway v hv) z.val hlift hz

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
