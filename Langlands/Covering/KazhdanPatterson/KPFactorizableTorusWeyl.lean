import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw

/-! # Weyl conjugation of the factorizable torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NumberField
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "T" => kpAdelicTorusPreimage D

private theorem localEmbedding_mem_torus_iff (q : V) (z : (D.localCocycle q).Extension) :
    D.localEmbedding q z ∈ T ↔ z ∈ kpLocalTorusPreimage D q := by
  change D.coverMap (RestrictedProduct.mulSingle D.liftedLevel q z) ∈ T ↔ _
  rw [coverMap_mem_kpAdelicTorusPreimage_iff]
  constructor
  · intro h
    simpa only [RestrictedProduct.mulSingle_eq_same] using h q
  · intro hz t
    by_cases h : t = q
    · subst t
      simpa only [RestrictedProduct.mulSingle_eq_same] using hz
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      exact (kpLocalTorusPreimage D t).one_mem

private theorem conj_mem_localTorus_iff (a : D.RestrictedLocalCovers)
    (ha : D.coverMap a ∈ Subgroup.normalizer (T : Set E))
    (q : V) (z : (D.localCocycle q).Extension) :
    MulAut.conj (a q) z ∈ kpLocalTorusPreimage D q ↔ z ∈ kpLocalTorusPreimage D q := by
  rw [← localEmbedding_mem_torus_iff D, ← localEmbedding_mem_torus_iff D q z]
  change D.localEmbedding q (a q * z * (a q)⁻¹) ∈ T ↔ _
  rw [← coverMap_conj_localEmbedding]
  exact (Subgroup.mem_normalizer_iff.mp ha _).symm

omit [NeZero n] in
private theorem adelicLocalProduct_map_conj
    (a : D.RestrictedLocalCovers) (H : ∀ q : V, Subgroup (D.localCocycle q).Extension) :
    kpAdelicLocalProduct D (fun q => (H q).map (MulAut.conj (a q)).toMonoidHom) =
      (kpAdelicLocalProduct D H).map (MulAut.conj (D.coverMap a)).toMonoidHom := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    let s := a⁻¹ * b * a
    refine ⟨D.coverMap s, ⟨s, ?_, rfl⟩, ?_⟩
    · intro q
      obtain ⟨m, hm, hmb⟩ := hb q
      have he : s q = m := (MulAut.conj (a q)).injective (by
        change a q * ((a q)⁻¹ * b q * a q) * (a q)⁻¹ = a q * m * (a q)⁻¹
        rw [show a q * m * (a q)⁻¹ = b q from hmb]
        group)
      rwa [he]
    · change D.coverMap a * D.coverMap s * (D.coverMap a)⁻¹ = D.coverMap b
      simp only [s, map_mul, map_inv]
      group
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a * b * a⁻¹, fun q => ⟨b q, hb q, rfl⟩, ?_⟩
    simp only [map_mul, map_inv]
    rfl

private theorem localMaximalAbelianFamily_map_conj
    (a : D.RestrictedLocalCovers) (ha : D.coverMap a ∈ Subgroup.normalizer (T : Set E))
    {H : ∀ q : V, Subgroup (D.localCocycle q).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D H) :
    IsKPLocalMaximalAbelianFamily D (fun q => (H q).map (MulAut.conj (a q)).toMonoidHom) := by
  let e (q : V) := MulAut.conj (a q)
  have hT (q : V) (x : (D.localCocycle q).Extension) :
      e q x ∈ kpLocalTorusPreimage D q ↔ x ∈ kpLocalTorusPreimage D q :=
    conj_mem_localTorus_iff D a ha q x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q _ ⟨x, hx, rfl⟩
    exact (hT q x).mpr (hH.1 q hx)
  · rintro q _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change e q x * e q y = e q y * e q x
    rw [← map_mul, ← map_mul, hH.2.1 q x hx y hy]
  · intro q P hHP hPT hPC z hz
    let Q := P.comap (e q).toMonoidHom
    have hHQ : H q ≤ Q := fun x hx => hHP ⟨x, hx, rfl⟩
    have hQT : Q ≤ kpLocalTorusPreimage D q := fun x hx => (hT q x).mp (hPT hx)
    have hQC (x : _) (hx : x ∈ Q) (y : _) (hy : y ∈ Q) : x * y = y * x := by
      apply (e q).injective
      simpa only [map_mul] using hPC (e q x) hx (e q y) hy
    obtain ⟨x, rfl⟩ := (e q).surjective z
    exact ⟨x, hH.2.2.1 q Q hHQ hQT hQC hz, rfl⟩
  · filter_upwards [hH.2.2.2, a.2] with q hq haq z hz
    let x := (e q).symm z
    have hx : e q x = z := (e q).apply_symm_apply z
    refine ⟨x, hq ⟨?_, (hT q x).mp (hx.symm ▸ hz.2)⟩, hx⟩
    change (a q)⁻¹ * z * a q ∈ D.liftedLevel q
    exact (D.liftedLevel q).mul_mem
      ((D.liftedLevel q).mul_mem ((D.liftedLevel q).inv_mem haq) hz.1) haq

open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)

private theorem rationalWeylLift_mem_normalizer_torus
    (rationalLift : RationalGL K r →* D.cocycle.Extension)
    (hLift : ∀ γ, kpNumberFieldAdelicProjection D (rationalLift γ) = AdelicGL.rational K r γ)
    (w : Equiv.Perm (Fin r)) :
    rationalLift (permGL K w) ∈ Subgroup.normalizer (T : Set E) := by
  let p := kpNumberFieldAdelicProjection D
  have hproj (v : Equiv.Perm (Fin r)) : p (rationalLift (permGL K v)) = permGL (Adeles K) v := by
    change kpNumberFieldAdelicProjection D (rationalLift _) = _
    rw [hLift]
    exact GroupScheme.GeneralLinear.map_permGL _ _
  have preservation (v : Equiv.Perm (Fin r)) (z : E) (hz : z ∈ T) :
      (rationalLift (permGL K v))⁻¹ * z * rationalLift (permGL K v) ∈ T := by
    obtain ⟨t, ht⟩ := hz
    change p ((rationalLift (permGL K v))⁻¹ * z * rationalLift (permGL K v)) ∈
      (diagonalMatrixUnits (Adeles K)).range
    change diagonalMatrixUnits (Adeles K) t = p z at ht
    rw [map_mul, map_mul, map_inv, hproj, ← ht, permGL_inv_mul_diagonalMatrixUnits_mul]
    exact ⟨_, rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro z
  constructor
  · intro hz
    have he : rationalLift (permGL K w⁻¹) = (rationalLift (permGL K w))⁻¹ := by
      rw [← map_inv]
      exact congrArg rationalLift (Units.ext rfl)
    simpa only [he, inv_inv] using preservation w⁻¹ z hz
  · intro hz
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      preservation w (rationalLift (permGL K w) * z * (rationalLift (permGL K w))⁻¹) hz

/-- The rational Weyl conjugate of a factorizable torus subgroup is again the
restricted product of a local maximal abelian family. -/
def KPFactorizableTorusWeylStatement (rationalLift : RationalGL K r →* D.cocycle.Extension) : Prop :=
  have := ‹NeZero n›;
  ∀ (w : Equiv.Perm (Fin r)) (H : ∀ q : V, Subgroup (D.localCocycle q).Extension),
    IsKPLocalMaximalAbelianFamily D H →
      ∃ H' : ∀ q : V, Subgroup (D.localCocycle q).Extension,
        IsKPLocalMaximalAbelianFamily D H' ∧
        kpAdelicLocalProduct D H' =
          (kpAdelicLocalProduct D H).map (MulAut.conj (rationalLift (permGL K w))).toMonoidHom

theorem kpFactorizableTorusWeyl (rationalLift : RationalGL K r →* D.cocycle.Extension)
    (hLift : ∀ γ, kpNumberFieldAdelicProjection D (rationalLift γ) = AdelicGL.rational K r γ) :
    KPFactorizableTorusWeylStatement D rationalLift := by
  intro w H hH
  obtain ⟨a, ha⟩ := D.coverMap_surjective (rationalLift (permGL K w))
  have hn : D.coverMap a ∈ Subgroup.normalizer (T : Set E) :=
    ha.symm ▸ rationalWeylLift_mem_normalizer_torus D rationalLift hLift w
  exact ⟨_, localMaximalAbelianFamily_map_conj D a hn hH,
    ha ▸ adelicLocalProduct_map_conj D a H⟩

end Langlands.KazhdanPatterson
