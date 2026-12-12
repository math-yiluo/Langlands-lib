import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinWhittakerProductStatement
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoProduct

open Filter KTheory Langlands.Global IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.ClassFieldTheory.Global
open scoped Classical
attribute [local instance] trivialCoefficientAction
universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
local notation "V" => NumberFieldPlace K

section General
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))

omit [NeZero n] in
theorem integral_torus (S : Finset (FinitePlace K)) (v : FinitePlace K) (hv : v ∉ S)
    (ht : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v) ≤
      kpRankTwoWhittakerLocalTorus D S (.inl v) := by
  rintro y ⟨hy, t, he⟩
  refine ⟨t, ?_, he⟩
  have hI : projection (D.localCocycle (.inl v)) y ∈ adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2 (.inl v) :=
    ((D.mem_liftedLevel_iff _ _).mp hy).2
  rw [← he, adelicTameLinearLevel, ite_eq_left ht, GeneralLinearGroup.mem_integralSubgroup] at hI
  simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_right hv]
  intro i _
  have hx : kpLocalExponent v (t i) = 1 := by
    apply kpLocalExponent_eq_one_of_mem
    · have h := hI.1 i i
      rwa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
    · have h := hI.2 i i
      rwa [← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
  change (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))) (kpLocalExponent v (t i)) = 1
  rw [hx, map_one]

omit [NeZero n] in
theorem commutes (S : Finset (FinitePlace K)) (T : Finset V) (ε : rootsOfUnity n K →* ℂˣ)
    (hε : Function.Injective ε) (f : D.cocycle.Extension → ℂ)
    (hgen : ∀ a g, f (inl D.cocycle a * g) = (ε a : ℂ) * f g)
    (htor : ∀ z ∈ kpRankTwoWhittakerAdelicTorus D S, ∃ c : ℂ, ∀ g, f (z * g) = c * f g)
    (hlevel : ∀ k ∈ D.liftedLevelAway (T : Set V), ∀ g, f (g * k) = f g)
    (x y : D.RestrictedLocalCovers) (hx : f (D.coverMap x) ≠ 0) (hy : f (D.coverMap y) ≠ 0)
    (v : FinitePlace K) (hv : v ∉ S) (hv' : Sum.inl v ∉ T)
    (ht : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hxv : x (.inl v) ∈ D.liftedLevel (.inl v))
    (k : (D.localCocycle (.inl v)).Extension) (hk : k ∈ D.liftedLevel (.inl v))
    (hm : y (.inl v) * k⁻¹ ∈ kpLocalTorusPreimage D (.inl v)) :
    ∀ z ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), Commute (y (.inl v) * k⁻¹) z := by
  let w : V := .inl v
  have hr (a : (D.localCocycle w).Extension) (ha : a ∈ D.liftedLevel w) (g) :
      f (g * D.localEmbedding w a) = f g := by
    apply hlevel
    refine D.mem_liftedLevelAway_iff.mpr
      ⟨RestrictedProduct.mulSingle D.liftedLevel w a, ?_, ?_, rfl⟩
    · intro j
      by_cases hj : j = w
      · subst j; rwa [RestrictedProduct.mulSingle_eq_same]
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]; exact one_mem _
    · intro j hj
      exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h : j = w => hv' (show w ∈ T from h ▸ hj))
  have move (b : D.RestrictedLocalCovers) (a : (D.localCocycle w).Extension) :
      D.coverMap b * D.localEmbedding w a = D.localEmbedding w (b w * a * (b w)⁻¹) * D.coverMap b := by
    rw [← coverMap_conj_localEmbedding, inv_mul_cancel_right]
  intro z hz
  obtain ⟨c, hc⟩ := htor _ (localEmbedding_mem_kpAdelicLocalProduct D
    (kpRankTwoWhittakerLocalTorus D S) w (integral_torus D S v hv ht hz))
  have hc1 : c = 1 := by
    have H := hr _ (mul_mem (mul_mem (inv_mem hxv) hz.1) hxv) (D.coverMap x)
    rw [move, show x w * ((x w)⁻¹ * z * x w) * (x w)⁻¹ = z by group, hc] at H
    exact mul_right_cancel₀ hx (H.trans (one_mul _).symm)
  obtain ⟨a, ha⟩ := exists_inl_of_mem_kpLocalTorusPreimage D w hm hz.2
  have he : y w * (k⁻¹ * z * k) * (y w)⁻¹ = inl (D.localCocycle w) a * z := by
    rw [show y w * (k⁻¹ * z * k) * (y w)⁻¹ = y w * k⁻¹ * z * (y w * k⁻¹)⁻¹ by group,
      ha, ← mul_assoc, mul_inv_cancel_right]
  have H := hr _ (mul_mem (mul_mem (inv_mem hk) hz.1) hk) (D.coverMap y)
  rw [move, he, map_mul, D.localEmbedding_inl, mul_assoc, hgen, hc, hc1, one_mul] at H
  have ha1 : a = 1 := by
    apply hε
    rw [map_one]
    exact Units.ext (mul_right_cancel₀ hy (H.trans (one_mul _).symm))
  rw [ha1, map_one, one_mul] at ha
  exact ha


def TameCenter : Prop := ∀ v : FinitePlace K, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n →
  ∀ x ∈ kpLocalTorusPreimage D (.inl v),
    (∀ y ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), Commute x y) →
    ∃ z ∈ kpLocalPowerCenterPreimage D 0 (.inl v),
      ∃ k ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), x = z * k

omit [NeZero n] in
theorem local_selmer (hd : TameCenter D) (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (x : (D.localCocycle (.inl v)).Extension) (t : Fin 2 → Kˣ)
    (hx : projection (D.localCocycle (.inl v)) x = GroupScheme.GeneralLinear.diagonalMatrixUnits
      (placeCompletion K (.inl v))
      (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)))
    (hcomm : ∀ y ∈ D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v), Commute x y) :
    (∀ i j, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i / t j)) ∧
      ∀ i, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i ^ ((2 : ℤ) - 1 + 2 * 2 * 0)) := by
  let u := fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)
  obtain ⟨z, ⟨p,hp,hpz⟩, k, hk, he⟩ := hd v hv x ⟨u, hx.symm⟩ hcomm
  have hproj : projection (D.localCocycle (.inl v)) k =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v)) (p⁻¹ * u) := by
    rw [show k = z⁻¹ * x by rw [he, inv_mul_cancel_left], map_mul, map_inv, hx, ← hpz, map_mul, map_inv]
  have hI : projection (D.localCocycle (.inl v)) k ∈ adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2 (.inl v) :=
    ((D.mem_liftedLevel_iff _ _).mp hk.1).2
  rw [hproj, adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at hI
  refine exists_pow_eq_unitExponent_of_torusScalarPower 0 v t p (p⁻¹ * u) hp
    (fun i => ⟨?_, ?_⟩) (mul_inv_cancel_left p u).symm
  · have h := hI.1 i i
    rwa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
  · have h := hI.2 i i
    rwa [← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h

theorem finite_support (hd : TameCenter D) (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ)
    (S : Finset (FinitePlace K)) (T : Finset V) (ε : rootsOfUnity n K →* ℂˣ)
    (hε : Function.Injective ε) (f : D.cocycle.Extension → ℂ)
    (hgen : ∀ a g, f (inl D.cocycle a * g) = (ε a : ℂ) * f g)
    (htor : ∀ z ∈ kpRankTwoWhittakerAdelicTorus D S, ∃ c : ℂ, ∀ g, f (z * g) = c * f g)
    (hlevel : ∀ k ∈ D.liftedLevelAway (T : Set V), ∀ g, f (g * k) = f g)
    (C : Set (Ideles K)) (hC : IsCompact C) :
    (QuotientGroup.mk' (kpRationalPowerCenterTorus D 0 σ) ''
      kpContributingRationalTuples D σ f C).Finite := by
  by_cases hn : ∃ g, f g ≠ 0
  swap
  · have hempty : kpContributingRationalTuples D σ f C = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro t ⟨_,_,_,_,_,_,hh⟩
      exact hn ⟨_,hh⟩
    simp [hempty]
  obtain ⟨g,hg⟩ := hn
  obtain ⟨x,rfl⟩ := D.coverMap_surjective g
  obtain ⟨SC, hSC⟩ := exists_subset_sUnitIdeles_of_isCompact hC
  have ht : Tendsto (Sum.inl : FinitePlace K → V) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  have hv : ∀ᶠ v : FinitePlace K in cofinite, v ∉ S ∧ Sum.inl v ∉ T ∧
      Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n ∧ x (.inl v) ∈ D.liftedLevel (.inl v) ∧ v ∉ SC := by
    have hT : ∀ᶠ v in cofinite, v ∉ T := by simp [eventually_cofinite]
    exact (show ∀ᶠ v in cofinite, v ∉ S by simp [eventually_cofinite]).and
      ((ht.eventually hT).and ((ht.eventually (eventually_kpNumberFieldTamePlaces n)).and
        ((ht.eventually x.eventually).and (by simp [eventually_cofinite]))))
  let R := (eventually_cofinite.mp hv).toFinset
  have hsub : kpContributingRationalTuples D σ f C ⊆
      {t | (∀ i j, t i / t j ∈ powerSelmer K n R) ∧
        ∀ i, t i ^ ((2 : ℤ) - 1 + 2 * 2 * 0) ∈ powerSelmer K n R} := by
    rintro t ⟨q, hq, k, hk, e, hpe, hne⟩
    obtain ⟨y, hy⟩ := D.coverMap_surjective (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e)
    have hsel (w : FinitePlace K) (hw : w ∉ R) :
        (∀ i j, ∃ a : Multiplicative ℤ, a ^ n = unitExponent K w (t i / t j)) ∧
        ∀ i, ∃ a : Multiplicative ℤ, a ^ n = unitExponent K w (t i ^ ((2 : ℤ) - 1 + 2 * 2 * 0)) := by
      obtain ⟨hs,ht,htame,hx,hwS⟩ := not_not.mp (mt (eventually_cofinite.mp hv).mem_toFinset.mpr hw)
      have he : kpAdelicGLEval 2 (.inl w) (kpNumberFieldAdelicProjection D e) ∈
          adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
            (kpNumberFieldTamePlaces (K := K) n) 2 (.inl w) := by
        rw [hpe, map_mul]
        exact mul_mem
          (kpAdelicGLEval_diagonalMatrixUnits_mem_adelicTameLinearLevel w htame hwS q
            fun i => hSC (hq i (Set.mem_univ i)))
          (kpAdelicGLEval_mem_adelicTameLinearLevel_of_mem_standardCompact w htame hk)
      let b := D.levelLift (.inl w) ⟨_, he⟩
      have hb : b ∈ D.liftedLevel (.inl w) := ⟨_,rfl⟩
      have hp : projection (D.localCocycle (.inl w)) (y (.inl w) * b⁻¹) =
          GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl w))
          (fun i => Units.map (algebraMap K (placeCompletion K (.inl w))).toMonoidHom (t i)) := by
        have h : (y (.inl w)).right = kpAdelicGLEval 2 (.inl w)
            (kpNumberFieldAdelicProjection D (D.coverMap y)) := by
          rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
          rfl
        rw [map_mul, map_inv]
        change (y (.inl w)).right * (kpAdelicGLEval 2 (.inl w) (kpNumberFieldAdelicProjection D e))⁻¹ = _
        rw [h, hy, map_mul, hσ, map_mul, kpAdelicGLEval_rational_diagonalMatrixUnits, mul_inv_cancel_right]
      exact local_selmer D hd w htame _ t hp (commutes D S T ε hε f hgen htor hlevel x y hg
        (by rwa [hy]) w hs ht htame hx b hb ⟨_,hp.symm⟩)
    exact ⟨fun i j => mem_powerSelmer_iff.mpr fun w hw => (hsel w hw).1 i j,
      fun i => mem_powerSelmer_iff.mpr fun w hw => (hsel w hw).2 i⟩
  refine (((finite_image_mk_torusScalarPowerSubgroup (NeZero.ne n) R 0 2).image
    (QuotientGroup.map _ _ (MonoidHom.id _) hle)).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨QuotientGroup.mk t, ⟨t, hsub ht, rfl⟩, rfl⟩

end General
end Langlands.KazhdanPatterson.RankTwoProduct
