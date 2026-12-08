import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerRationalIntersectionStatement
import Langlands.Covering.KazhdanPatterson.KPSIntegerPowerDecompositionProof

/-! # The rational intersection of the rank-two Whittaker inducing torus -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory (NumberFieldPlace placeCompletion)
open Langlands.Global
open Langlands.ClassFieldTheory.Global (exponentMod ideleCoordinate ideleCoordinate_unitEmbedding
  localPowers mem_localPowers_iff)
open Langlands.Global.HeckeDivisor (ideleDivisor_apply_eq_ord ord_eq_neg_unitsExponent
  principalDivisor)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]

private noncomputable def principalCoordinate (v : FinitePlace K) : Kˣ →* (FiniteCompletion K v)ˣ :=
  (ideleCoordinate v).comp (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K)

private theorem compare_finitePrincipalCoordinate (v : FinitePlace K) (a : Kˣ) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom a) =
        principalCoordinate v a := by
  apply Units.ext
  change finitePlaceCompletionRingEquiv v
      (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion (a : K)) =
    (ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a) : FiniteCompletion K v)
  rw [ideleCoordinate_unitEmbedding, finitePlaceCompletionRingEquiv_toCompletion,
    NumberField.FinitePlace.embedding_apply]
  rfl

private theorem principalCoordinate_mem_exponentMod_ker_iff
    (v : FinitePlace K) (n : ℕ) (a : Kˣ) :
    principalCoordinate v a ∈ (exponentMod v n).ker ↔ (n : ℤ) ∣ principalDivisor a v := by
  rw [MonoidHom.mem_ker, principalDivisor, ideleDivisor_apply_eq_ord, ord_eq_neg_unitsExponent,
    dvd_neg]
  exact Multiplicative.ofAdd.injective.eq_iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)

private theorem principalCoordinate_mul_pow_mem_localPowers_iff
    (v : FinitePlace K) (n : ℕ) (b e : Kˣ) :
    principalCoordinate v (b ^ n * e) ∈ localPowers v n ↔
      principalCoordinate v e ∈ localPowers v n := by
  rw [map_mul, map_pow]
  exact (localPowers v n).mul_mem_cancel_left
    ((mem_localPowers_iff v n _).2 ⟨principalCoordinate v b, rfl⟩)

private theorem mem_rankTwoWhittakerAdelicTorus_iff {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (S : Finset (FinitePlace K)) (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (t : Fin 2 → Kˣ) :
    σ (diagonalMatrixUnits K t) ∈ kpRankTwoWhittakerAdelicTorus D S ↔
      (∀ i v, v ∉ S → (n : ℤ) ∣ principalDivisor (t i) v) ∧
        ∀ v ∈ S, principalCoordinate v (t 0) ∈ localPowers v n := by
  classical
  let g := diagonalMatrixUnits K t
  let d (v : NumberFieldPlace K) (i : Fin 2) : (placeCompletion K v)ˣ :=
    Units.map (algebraMap K (placeCompletion K v)).toMonoidHom (t i)
  have hlevel := (eventually_adelicTameLinearLevel_eq (K := K) n 2).mono fun _ hv => hv.ge
  have hright : (σ g).right =
      adelicLinearDiagonal kpNumberFieldIntegralRings kpNumberFieldAdeleDiagonal hlevel g := by
    apply (kpNumberFieldAdelicLinearHomeomorph (K := K) n 2).injective
    rw [← kpNumberFieldAdelicProjection_apply D, hσ, kpNumberFieldAdelicLinearHomeomorph_diagonal]
  have hlocal (x : D.RestrictedLocalCovers) (hx : D.coverMap x = σ g) (v : NumberFieldPlace K) :
      x v ∈ kpRankTwoWhittakerLocalTorus D S v ↔ d v ∈ kpRankTwoWhittakerTorusCoordinates n S v := by
    have hmat : (x v).right = diagonalMatrixUnits (placeCompletion K v) (d v) := by
      rw [← D.coverMap_right_apply x v, hx, hright, adelicLinearDiagonal_apply]
      apply Units.ext
      change (Matrix.diagonal (fun i => (t i : K))).map (algebraMap K (placeCompletion K v)) =
        Matrix.diagonal (fun i => algebraMap K (placeCompletion K v) (t i : K))
      exact Matrix.diagonal_map (map_zero _)
    change (x v).right ∈ (kpRankTwoWhittakerTorusCoordinates n S v).map
      (diagonalMatrixUnits (placeCompletion K v)) ↔ _
    rw [hmat]
    apply Subgroup.mem_map_iff_mem
    intro a b hab
    apply MulEquiv.piUnits.symm.injective
    exact Units.map_injective
      (f := (Matrix.diagonalRingHom (Fin 2) (placeCompletion K v)).toMonoidHom)
      Matrix.diagonal_injective hab
  have hplaces : σ g ∈ kpRankTwoWhittakerAdelicTorus D S ↔
      ∀ v, d v ∈ kpRankTwoWhittakerTorusCoordinates n S v := by
    rw [kpRankTwoWhittakerAdelicTorus, kpAdelicLocalProduct, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, hcover⟩ v
      exact (hlocal x hcover v).1 (hx v)
    · intro hd
      obtain ⟨x, hx⟩ := D.coverMap_surjective (σ g)
      exact ⟨x, fun v => (hlocal x hx v).2 (hd v), hx⟩
  have hfinite (v : FinitePlace K) :
      d (.inl v) ∈ kpRankTwoWhittakerTorusCoordinates n S (.inl v) ↔
        if v ∈ S then principalCoordinate v (t 0) ∈ localPowers v n
        else ∀ i, (n : ℤ) ∣ principalDivisor (t i) v := by
    by_cases hv : v ∈ S
    · simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_left hv, Subgroup.mem_comap,
        MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
      exact Iff.of_eq (congrArg (· ∈ localPowers v n) (compare_finitePrincipalCoordinate v (t 0)))
    · simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_right hv, Subgroup.mem_pi, Set.mem_univ,
        true_implies, Subgroup.mem_comap]
      exact forall_congr' fun i =>
        (Iff.of_eq (congrArg (· ∈ (exponentMod v n).ker)
          (compare_finitePrincipalCoordinate v (t i)))).trans
          (principalCoordinate_mem_exponentMod_ker_iff v n (t i))
  change σ g ∈ kpRankTwoWhittakerAdelicTorus D S ↔ _
  rw [hplaces]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i v hv
      have hd := (hfinite v).1 (h (.inl v))
      rw [ite_eq_right hv] at hd
      exact hd i
    · intro v hv
      simpa only [ite_eq_left hv] using (hfinite v).1 (h (.inl v))
  · rintro ⟨hdiv, hpow⟩ (v | v)
    · apply (hfinite v).2
      by_cases hv : v ∈ S
      · simpa only [ite_eq_left hv] using hpow v hv
      · simpa only [ite_eq_right hv] using fun i => hdiv i v hv
    · exact Subgroup.mem_top _

/-- The rational intersection formula for the rank-two Whittaker inducing torus,
as in Kazhdan–Patterson, *Metaplectic forms*, §II.3, pp. 128–129. -/
theorem kpRankTwoWhittakerRationalIntersection :
    KPRankTwoWhittakerRationalIntersectionStatement.{u, w} := by
  intro K _ _ n _ A _ D S hS σ hσ t
  rw [mem_rankTwoWhittakerAdelicTorus_iff D S σ hσ t]
  constructor
  · rintro ⟨hdiv, hpow⟩
    choose b e he using fun i => (kpSIntegerPowerDecomposition K S n hS (t i)).1 (hdiv i)
    refine ⟨b, e, he, ?_⟩
    intro v hv
    have h := hpow v hv
    rw [he 0] at h
    exact (principalCoordinate_mul_pow_mem_localPowers_iff v n (b 0) (e 0 : Kˣ)).1 h
  · rintro ⟨b, e, he, hpow⟩
    refine ⟨fun i => (kpSIntegerPowerDecomposition K S n hS (t i)).2 ⟨b i, e i, he i⟩, ?_⟩
    intro v hv
    rw [he 0]
    exact (principalCoordinate_mul_pow_mem_localPowers_iff v n (b 0) (e 0 : Kˣ)).2 (hpow v hv)

end Langlands.KazhdanPatterson
