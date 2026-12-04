import Langlands.BaseChange.AuxiliaryGroupTest
import Langlands.BaseChange.AuxiliaryTransferUnit

/-!
# Restriction of scalars and congruence subgroups

Let `E/F` be an extension of nonarchimedean local fields with an integral basis `b`, and let
`ϖ` be a uniformizer of `F` whose image `ϖ'` is a uniformizer of `E`. The restriction of
scalars `ι = restrictionEmbedding b m` maps the principal congruence subgroup `K_a(E)` of
`GL_m(O_E)` into `K_a(F)` of `GL_{md}(O_F)`, and `ι(h) ∈ K_a(F)` only if `h ∈ K_a(E)`. With
`ζ_G = ι(ζ_H)`, the preimage under `ι` of the support `ζ_G Fˣ K_a(F)` of the auxiliary test on
`GL_{md}(F)` is `ζ_H Fˣ K_a(E)`. In the construction used here, which follows Henniart–Herb,
*Automorphic induction for GL(n)*, Appendix A.1–A.2 (printed pp. 185–186), with a scalar
support window, this preimage is the window of the single summand `f₁ = A · Δ · (φ ∘ ι)` of the
test on `GL_m(E)`. The assembled test `∑_τ μ_H(K_τ)⁻¹ · f₁ ∘ τ` is supported in the union of the
Galois translates `τ⁻¹(ζ_H Fˣ K_a(E))`, which is in general larger than `ζ_H Fˣ K_a(E)`.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} {b : Module.Basis (Fin d) F E} (hb : IsIntegralBasis b)
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
  (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
include hb hϖ hϖϖ in
/-- Divisibility by `ϖ^a` is detected after restriction. -/
theorem IsIntegralBasis.restrictionIntegral_eq_smul_iff {m : ℕ} (a : ℕ)
    (Z : Matrix (Fin m) (Fin m) 𝒪[E]) :
    (∃ W, hb.restrictionIntegral m Z = ϖ ^ a • W) ↔ ∃ Y, Z = ϖ' ^ a • Y := by
  have hpow : ((ϖ' ^ a : 𝒪[E]) : E) = algebraMap F E ((ϖ ^ a : 𝒪[F]) : F) := by
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hϖϖ, map_pow]
  have hϖ0 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hϖa0 : ((ϖ ^ a : 𝒪[F]) : F) ≠ 0 := by
    rw [SubmonoidClass.coe_pow]
    exact pow_ne_zero _ hϖ0
  constructor
  · rintro ⟨W, hW⟩
    set Y : Matrix (Fin m) (Fin m) E := ((ϖ ^ a : 𝒪[F]) : F)⁻¹ • Z.map 𝒪[E].subtype with hYdef
    have hY : restrictionMatrixAlgHom b m Y = W.map 𝒪[F].subtype := by
      have h1 : (hb.restrictionIntegral m Z).map 𝒪[F].subtype =
          (ϖ ^ a • W).map 𝒪[F].subtype := congrArg (fun X => X.map 𝒪[F].subtype) hW
      rw [hb.restrictionIntegral_map] at h1
      have h2 : (ϖ ^ a • W).map 𝒪[F].subtype = ((ϖ ^ a : 𝒪[F]) : F) • W.map 𝒪[F].subtype := by
        ext i j
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
        rfl
      rw [hYdef, map_smul, h1, h2, smul_smul, inv_mul_cancel₀ hϖa0, one_smul]
    have hYint : ∀ i j, Y i j ∈ 𝒪[E] :=
      (hb.restriction_mem_iff Y).1 (fun i j => by rw [hY]; exact (W i j).2)
    refine ⟨Matrix.of fun i j => ⟨Y i j, hYint i j⟩, ?_⟩
    apply map_subtype_injective
    ext i j
    change (Z i j : E) = ((ϖ' ^ a : 𝒪[E]) : E) * Y i j
    rw [hYdef, Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def, hpow, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hϖa0, map_one, one_mul]
    rfl
  · rintro ⟨Y, rfl⟩
    exact ⟨hb.restrictionIntegral m Y, hb.restrictionIntegral_smul hpow Y⟩

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem mem_ker_of_sub_one_eq_smul {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {π : 𝒪[K]} (a : ℕ) {g : Matrix.GeneralLinearGroup (Fin n) 𝒪[K]}
    {B : Matrix (Fin n) (Fin n) 𝒪[K]} (h : (g : Matrix (Fin n) (Fin n) 𝒪[K]) - 1 = π ^ a • B) :
    g ∈ (Matrix.GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (levelIdeal π a))).ker := by
  rw [mem_ker_levelIdeal_iff]
  intro i j
  have := congrFun (congrFun h i) j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The restriction of scalars on units of `O_E`. -/
abbrev IsIntegralBasis.restrictionUnits (hb : IsIntegralBasis b) (m : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) 𝒪[E] →* Matrix.GeneralLinearGroup (Fin (m * d)) 𝒪[F] :=
  Units.map (hb.restrictionIntegral m).toMonoidHom

include hb hϖ hϖ' hϖϖ in
/-- **Congruence subgroups.** `ι(h) ∈ K_a(F)` exactly when `h ∈ K_a(E)`. -/
theorem restrictionEmbedding_mem_principalCongruence_iff {m : ℕ} (a : ℕ)
    (h : GeneralLinear m E) :
    restrictionEmbedding b m h ∈ principalCongruence (n := Fin (m * d)) hϖ a ↔
      h ∈ principalCongruence (n := Fin m) hϖ' a := by
  constructor
  · intro hh
    obtain ⟨g₀, hg₀, hgh⟩ := Subgroup.mem_map.1 hh
    obtain ⟨W, hW⟩ := exists_sub_one_eq_smul_of_mem_ker (N := m * d) a hg₀
    -- `h` is integral with integral inverse
    have hint : ∀ i j, (h : Matrix (Fin m) (Fin m) E) i j ∈ 𝒪[E] := by
      refine (hb.restriction_mem_iff _).1 fun i j => ?_
      rw [← restrictionEmbedding_val, ← hgh, integralMap_val]
      exact (g₀ i j).2
    have hint' : ∀ i j, ((h⁻¹ : GeneralLinear m E) : Matrix (Fin m) (Fin m) E) i j ∈ 𝒪[E] := by
      refine (hb.restriction_mem_iff _).1 fun i j => ?_
      rw [← restrictionEmbedding_val, map_inv, ← hgh, ← map_inv, integralMap_val]
      exact ((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin (m * d)) 𝒪[F]) i j).2
    obtain ⟨h₀, rfl⟩ := (mem_range_integralMap_iff h).2 ⟨hint, hint'⟩
    have hres : hb.restrictionUnits m h₀ = g₀ := by
      apply integralMap_injective
      rw [hgh, AuxiliaryTransfer.restrictionEmbedding_integralMap hb h₀]
    have hW' : hb.restrictionIntegral m ((h₀ : Matrix (Fin m) (Fin m) 𝒪[E]) - 1) = ϖ ^ a • W := by
      rw [map_sub, map_one, ← hW, ← hres]
      rfl
    obtain ⟨Y, hY⟩ := (hb.restrictionIntegral_eq_smul_iff hϖ hϖϖ a _).1 ⟨W, hW'⟩
    exact Subgroup.mem_map.2 ⟨h₀, mem_ker_of_sub_one_eq_smul a hY, rfl⟩
  · intro hh
    obtain ⟨h₀, hh₀, rfl⟩ := Subgroup.mem_map.1 hh
    obtain ⟨B, hB⟩ := exists_sub_one_eq_smul_of_mem_ker (N := m) a hh₀
    obtain ⟨W, hW⟩ := (hb.restrictionIntegral_eq_smul_iff hϖ hϖϖ a _).2 ⟨B, hB⟩
    refine Subgroup.mem_map.2 ⟨hb.restrictionUnits m h₀, mem_ker_of_sub_one_eq_smul a (B := W) ?_,
      (AuxiliaryTransfer.restrictionEmbedding_integralMap hb h₀).symm⟩
    rw [← hW, map_sub, map_one]
    rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem restrictionEmbedding_zetaGL {m : ℕ} (ζ : Matrix (Fin m) (Fin m) 𝒪[E]) (hζ : IsUnit ζ)
    (hζG : IsUnit (hb.restrictionIntegral m ζ)) :
    restrictionEmbedding b m (zetaGL ζ hζ) = zetaGL (hb.restrictionIntegral m ζ) hζG := by
  apply Units.ext
  rw [restrictionEmbedding_val, zetaGL_val, zetaGL_val, ← hb.restrictionIntegral_map]

include hb hϖ hϖ' hϖϖ in
/-- **The support on `GL_m(E)`.** The preimage of the support `ζ_G Fˣ K_a(F)` under
restriction is `ζ_H Fˣ K_a(E)`. -/
theorem restrictionEmbedding_mem_testSet_iff {m : ℕ} (ζ : Matrix (Fin m) (Fin m) 𝒪[E])
    (hζ : IsUnit ζ) (hζG : IsUnit (hb.restrictionIntegral m ζ)) (a : ℕ) (h : GeneralLinear m E) :
    restrictionEmbedding b m h ∈ testSet (hb.restrictionIntegral m ζ) hζG hϖ a ↔
      ∃ z : Fˣ, ∃ k ∈ principalCongruence (n := Fin m) hϖ' a,
        h = zetaGL ζ hζ * (fieldScalar m z * k) := by
  have hzeta := restrictionEmbedding_zetaGL hb ζ hζ hζG
  rw [mem_testSet_iff]
  constructor
  · rintro ⟨z, kG, hkG, hh⟩
    set k := (fieldScalar m z)⁻¹ * ((zetaGL ζ hζ)⁻¹ * h) with hkdef
    have hk : restrictionEmbedding b m k = kG := by
      rw [hkdef, map_mul, map_mul, map_inv, map_inv, hzeta, restrictionEmbedding_fieldScalar, hh]
      change (GeneralLinear.scalar z)⁻¹ * ((zetaGL (hb.restrictionIntegral m ζ) hζG)⁻¹ *
        (zetaGL (hb.restrictionIntegral m ζ) hζG * (GeneralLinear.scalar z * kG))) = kG
      group
    have hkK : k ∈ principalCongruence (n := Fin m) hϖ' a :=
      (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a k).1 (hk ▸ hkG)
    refine ⟨z, k, hkK, ?_⟩
    rw [hkdef]
    group
  · rintro ⟨z, k, hk, rfl⟩
    refine ⟨z, restrictionEmbedding b m k,
      (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a k).2 hk, ?_⟩
    rw [map_mul, map_mul, hzeta, restrictionEmbedding_fieldScalar]

end Langlands.BaseChange.ResidueRigidity
