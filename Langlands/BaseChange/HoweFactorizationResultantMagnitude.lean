import Langlands.BaseChange.CyclicInductionMultiplicationResultant
import Langlands.BaseChange.HoweFactorizationRootDifferences
import Langlands.BushnellKutzko.CorestrictionIntegers

/-! # Conjugated minimal-polynomial evaluations in a tame Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField _root_.Polynomial ValuativeRel
open scoped IntermediateField

universe u v w

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  {L : Type w} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

local notation "ι" => IsScalarTower.toAlgHom F K L

private theorem fixes_adjoin_of_fixes_generator (τ : K →ₐ[F] L) {δ x : K}
    (hδ : ι δ = τ δ) (hx : x ∈ F⟮δ⟯) : τ x = ι x := by
  let A : IntermediateField F K :=
    (τ.toRingHom.eqLocusField (ι).toRingHom).toIntermediateField fun a =>
      (τ.commutes a).trans ((ι).commutes a).symm
  exact (IntermediateField.adjoin_simple_le_iff.mpr (show δ ∈ A from hδ.symm)) hx

private theorem embeddingsExtending_filter_eq (E : IntermediateField F K) {δ : K}
    (σ : E ≃ₐ[F] E) (σ' : ↥(E ⊔ F⟮δ⟯) ≃ₐ[F] ↥(E ⊔ F⟮δ⟯))
    (hσ' : ∀ a : E, σ' (inclusion le_sup_left a) = inclusion le_sup_left (σ a))
    (hfix : ∀ a : ↥(E ⊔ F⟮δ⟯), (a : K) ∈ F⟮δ⟯ → σ' a = a)
    [FiniteDimensional F K] :
    open scoped Classical in
    (embeddingsExtending ((IsScalarTower.toAlgHom F E L).comp σ.toAlgHom)).filter
        (fun τ => ι δ = τ δ) =
      embeddingsExtending ((IsScalarTower.toAlgHom F ↥(E ⊔ F⟮δ⟯) L).comp σ'.toAlgHom) := by
  classical
  let M := E ⊔ F⟮δ⟯
  let θ := (IsScalarTower.toAlgHom F E L).comp σ.toAlgHom
  let ρ := (IsScalarTower.toAlgHom F M L).comp σ'.toAlgHom
  let j : E →ₐ[F] M := inclusion le_sup_left
  have hθ (a : E) : ρ (j a) = θ a :=
    congrArg (IsScalarTower.toAlgHom F M L) (hσ' a)
  have hρ (a : M) (ha : (a : K) ∈ F⟮δ⟯) : ρ a = ι (a : K) :=
    congrArg (IsScalarTower.toAlgHom F M L) (hfix a ha)
  ext τ
  simp only [Finset.mem_filter, mem_embeddingsExtending]
  change ((∀ a : E, τ (a : K) = θ a) ∧ ι δ = τ δ) ↔ ∀ a : M, τ (a : K) = ρ a
  constructor
  · rintro ⟨hE, hδ⟩
    let g : M →ₐ[F] L := τ.comp M.val
    let A : IntermediateField F M :=
      (g.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun a =>
        (g.commutes a).trans (ρ.commutes a).symm
    have hEA : E ≤ IntermediateField.lift A := fun x hx =>
      (mem_lift (E := A) (j ⟨x, hx⟩)).mpr ((hE ⟨x, hx⟩).trans (hθ ⟨x, hx⟩).symm)
    have hDA : F⟮δ⟯ ≤ IntermediateField.lift A := by
      intro x hx
      let a : M := ⟨x, (le_sup_right : F⟮δ⟯ ≤ M) hx⟩
      exact (mem_lift (E := A) a).mpr
        ((fixes_adjoin_of_fixes_generator τ hδ hx).trans (hρ a hx).symm)
    exact fun a => (mem_lift (E := A) a).mp ((sup_le hEA hDA) a.property)
  · intro h
    refine ⟨fun a => (h (j a)).trans (hθ a), ?_⟩
    let a : M := ⟨δ, (le_sup_right : F⟮δ⟯ ≤ M) (mem_adjoin_simple_self F δ)⟩
    exact ((h a).trans (hρ a (mem_adjoin_simple_self F δ))).symm

private theorem embeddingsExtending_filter_eq_empty [FiniteDimensional F K]
    (E : IntermediateField F K) (σ : E ≃ₐ[F] E) {δ : K}
    (h : ∃ x : E, (x : K) ∈ F⟮δ⟯ ∧ σ x ≠ x) :
    open scoped Classical in
    (embeddingsExtending ((IsScalarTower.toAlgHom F E L).comp σ.toAlgHom)).filter
        (fun τ => ι δ = τ δ) = ∅ := by
  classical
  obtain ⟨x, hx, hσx⟩ := h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro τ hτ
  obtain ⟨hτ, hτδ⟩ := Finset.mem_filter.mp hτ
  have h := (mem_embeddingsExtending.mp hτ x).symm.trans
    (fixes_adjoin_of_fixes_generator τ hτδ hx)
  exact hσx (Subtype.ext ((algebraMap K L).injective h))

variable [FiniteDimensional F K] [Algebra.IsSeparable F K]

omit [Algebra.IsSeparable F K] in
private theorem splits_map_relative_minpoly [Normal F L] (A : IntermediateField F K)
    (θ : A →ₐ[F] L) (a : K) : ((minpoly A a).map θ.toRingHom).Splits := by
  have hd := Polynomial.map_dvd θ.toRingHom (minpoly.dvd_map_of_isScalarTower F A a)
  have hθ : θ.toRingHom.comp (algebraMap F A) = algebraMap F L :=
    RingHom.ext θ.commutes
  rw [Polynomial.map_map, hθ] at hd
  have hs := Normal.splits (inferInstance : Normal F L) (algebraMap K L a)
  rw [minpoly.algebraMap_eq (algebraMap K L).injective a] at hs
  exact hs.of_dvd (Polynomial.map_ne_zero
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) a))) hd

omit [FiniteDimensional F K] [Algebra.IsSeparable F K] in
private theorem relative_primitive_of_mem_adjoin (A : IntermediateField F K) {a b : K}
    (ha : F⟮a⟯ = ⊤) (hab : a ∈ A⟮b⟯) : A⟮b⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective F
  have h : F⟮a⟯ ≤ A⟮b⟯.restrictScalars F := IntermediateField.adjoin_simple_le_iff.mpr hab
  rw [ha] at h
  exact top_unique h

section LocalFields

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local instance howeResultantBaseNorm : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance howeResultantBaseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance howeResultantBaseUltrametric : IsUltrametricDist F :=
  LocalGalois.localNormedField_ultrametric F

omit [Algebra.IsSeparable F K] in
private theorem spectralNorm_coe_unit (y : (subfieldIntegers F K)ˣ) :
    spectralNorm F K ((y : subfieldIntegers F K) : K) = 1 := by
  let := LocalField.FiniteExtension.normedField F K
  let a := Units.map (subfieldIntegers F K).val.toMonoidHom y
  change ‖(a : K)‖ = 1
  apply le_antisymm
  · exact (mem_subfieldIntegers_iff_norm_le_one F K _).mp (y : subfieldIntegers F K).property
  · have h := (mem_subfieldIntegers_iff_norm_le_one F K _).mp
      (↑(y⁻¹) : subfieldIntegers F K).property
    change ‖(↑(a⁻¹) : K)‖ ≤ 1 at h
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr a.ne_zero)] at h
    exact h

private theorem spectralNorm_aeval_conjugated_minpoly [FiniteDimensional F L] [Normal F L]
    (A : IntermediateField F K) (σ : A ≃ₐ[F] A) (a : K) (ha : A⟮a⟯ = ⊤) :
    letI := LocalField.FiniteExtension.normedField F L
    spectralNorm F K (aeval a ((minpoly A a).map σ.toRingHom)) =
      ∏ τ ∈ embeddingsExtending ((IsScalarTower.toAlgHom F A L).comp σ.toAlgHom),
        ‖ι a - τ a‖ := by
  let := LocalField.FiniteExtension.normedField F L
  rw [spectralNorm.eq_of_tower (K := F) (L := L)]
  change ‖algebraMap K L (aeval a ((minpoly A a).map σ.toRingHom))‖ = _
  let θ := (IsScalarTower.toAlgHom F A L).comp σ.toAlgHom
  have hs := splits_map_relative_minpoly A θ a
  change ((minpoly A a).map ((algebraMap A L).comp σ.toRingHom)).Splits at hs
  rw [map_aeval_conjugated_minpoly (L := L) σ a a ha
    (Algebra.IsSeparable.isSeparable A a) hs, norm_prod]
  rfl

private theorem spectralNorm_aeval_howeFactorization [FiniteDimensional F L] [Normal F L]
    (E : IntermediateField F K) (σ : E ≃ₐ[F] E) {γ δ : Kˣ}
    (y : (subfieldIntegers F K)ˣ) (hy : (y : subfieldIntegers F K) - 1 ∈ subfieldMaximalIdeal F K)
    (hγ : (γ : K) = (δ : K) * ((y : subfieldIntegers F K) : K)) (ha : F⟮(γ : K)⟯ = ⊤)
    {N : ℕ} (hN : IsUnit (N : 𝒪[F])) {c : F}
    (hδ : (δ : K) ^ N = algebraMap F K c) :
    open scoped Classical in
    letI := LocalField.FiniteExtension.normedField F L
    spectralNorm F K (aeval (γ : K) ((minpoly E (γ : K)).map σ.toRingHom)) =
      spectralNorm F K (δ : K) ^ Module.finrank E K *
        ∏ τ ∈ (embeddingsExtending ((IsScalarTower.toAlgHom F E L).comp σ.toAlgHom)).filter
          (fun τ => ι (δ : K) = τ (δ : K)),
            ‖ι ((y : subfieldIntegers F K) : K) - τ ((y : subfieldIntegers F K) : K)‖ := by
  classical
  let := LocalField.FiniteExtension.normedField F L
  let θ := (IsScalarTower.toAlgHom F E L).comp σ.toAlgHom
  let S := embeddingsExtending (K := K) θ
  let a : K := (y : subfieldIntegers F K)
  have haE := relative_primitive_of_mem_adjoin E ha (mem_adjoin_simple_self E (γ : K))
  have hcard : S.card = Module.finrank E K :=
    card_embeddingsExtending θ _ haE (Algebra.IsSeparable.isSeparable E _)
      (splits_map_relative_minpoly E θ _)
  have hyι : ‖ι a‖ = 1 := (spectralNorm.eq_of_tower (K := F) (L := L) a).symm.trans
    (spectralNorm_coe_unit y)
  rw [spectralNorm_aeval_conjugated_minpoly (L := L) E σ _ haE,
    ← hcard, spectralNorm.eq_of_tower (K := F) (L := L) (δ : K)]
  change (∏ τ ∈ S, ‖ι (γ : K) - τ (γ : K)‖) = ‖ι (δ : K)‖ ^ S.card *
    ∏ τ ∈ S.filter (fun τ => ι (δ : K) = τ (δ : K)), ‖ι a - τ a‖
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : ι (δ : K) = τ (δ : K)
  · rw [ite_eq_left h, hγ, map_mul, map_mul, ← h, ← mul_sub, norm_mul]
  · rw [ite_eq_right h, mul_one]
    have hγ0 : ι (γ : K) ≠ 0 := (map_ne_zero ι).mpr γ.ne_zero
    have hdiff : ‖ι (γ : K) - τ (γ : K)‖ / ‖ι (γ : K)‖ = 1 := by
      rw [← norm_div, sub_div, div_self hγ0, ← norm_neg, neg_sub]
      simpa only [← hγ, ite_eq_right h] using
        norm_relativeRootDifference_of_howeFactorization ι τ hy hN hδ
    calc
      _ = ‖ι (γ : K)‖ := (div_eq_iff (norm_ne_zero_iff.mpr hγ0)).mp hdiff |>.trans
        (one_mul _)
      _ = _ := by rw [hγ, map_mul, norm_mul, hyι, mul_one]

/-- In a tame Howe factorization, the conjugated minimal-polynomial evaluation
has a spectral norm given by the scale factor and the residual evaluation
when the coefficient automorphism extends to the compositum and fixes `F(δ)`.
If it moves an element of that intersection, only the scale factor remains. -/
def HoweFactorizationResultantMagnitudeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (K : Type v) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (E : IntermediateField F K) (σ : E ≃ₐ[F] E) (γ δ : Kˣ)
    (y : (subfieldIntegers F K)ˣ) (N : ℕ) (c : F),
    (y : subfieldIntegers F K) - 1 ∈ subfieldMaximalIdeal F K →
    (γ : K) = (δ : K) * ((y : subfieldIntegers F K) : K) →
    F⟮(γ : K)⟯ = ⊤ → IsUnit (N : 𝒪[F]) → (δ : K) ^ N = algebraMap F K c →
    let D := F⟮(δ : K)⟯
    let M := E ⊔ D
    let a := ((y : subfieldIntegers F K) : K)
    let t := spectralNorm F K (δ : K) ^ Module.finrank E K
    let s := spectralNorm F K (aeval (γ : K) ((minpoly E (γ : K)).map σ.toRingHom))
    (∀ σ' : M ≃ₐ[F] M,
      (∀ x : E, σ' (inclusion le_sup_left x) = inclusion le_sup_left (σ x)) →
      (∀ x : M, (x : K) ∈ D → σ' x = x) →
      s = t * spectralNorm F K (aeval a ((minpoly M a).map σ'.toRingHom))) ∧
    ((∃ x : E, (x : K) ∈ D ∧ σ x ≠ x) → s = t)

set_option maxHeartbeats 800000 in
/-- Proof of `HoweFactorizationResultantMagnitudeStatement`. -/
theorem howeFactorizationResultantMagnitude : HoweFactorizationResultantMagnitudeStatement.{u, v} := by
  classical
  intro F _ _ _ _ K _ _ _ _ E σ γ δ y N c hy hγ ha hN hδ D M a t s
  let L := normalClosure F K (AlgebraicClosure K)
  have hS := spectralNorm_aeval_howeFactorization (L := L) E σ y hy hγ ha hN hδ
  change s = t * _ at hS
  constructor
  · intro σ' hσ' hfix
    have haM : M⟮a⟯ = ⊤ := by
      apply relative_primitive_of_mem_adjoin M ha
      rw [hγ]
      have hδM := (le_sup_right : D ≤ M) (mem_adjoin_simple_self F (δ : K))
      exact mul_mem (M⟮a⟯.algebraMap_mem ⟨δ, hδM⟩) (mem_adjoin_simple_self M a)
    rw [hS, embeddingsExtending_filter_eq E σ σ' hσ' hfix,
      ← spectralNorm_aeval_conjugated_minpoly (L := L) M σ' a haM]
  · intro h
    rw [hS, embeddingsExtending_filter_eq_empty (L := L) E σ h, Finset.prod_empty, mul_one]

end LocalFields

end Langlands.BaseChange
