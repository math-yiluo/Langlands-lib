import Langlands.BaseChange.AuxiliaryRestrictionCongruence
import Langlands.BaseChange.AuxiliaryResidueTrace
import Langlands.BaseChange.AuxiliaryCharacterExtension
import Langlands.BaseChange.CyclicInductionCentralizer

/-!
# Preparations for the auxiliary test on `GL_m(E)`

Compatibilities of restriction of scalars `ι` with the characters used in the auxiliary
construction of Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
pp. 185–186):

* the character `ψ_β` of `K_a` on `GL_{md}(F)`, for `β_G = ϖ^{1-2a} ι(ζ_H)`, restricts along `ι`
  to the character `ψ_β` on `GL_m(E)` built from `ψ ∘ Tr_{E/F}` and `β_H = ϖ^{1-2a} ζ_H`;
* the residue of the restriction of `ζ_H k₀` is that of `ζ_H` when `k₀ ≡ 1` modulo `ϖ`;
* the subgroups `Z H` of products of scalars from a subgroup `Z` of `Lˣ` with a subgroup `H`.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u v

section SubScalarMul

variable {L : Type*} [Field L] {n : Type*} [Fintype n] [DecidableEq n]

/-- The subgroup `Z H` of products of scalars in `Z ≤ Lˣ` with elements of `H`. -/
def subScalarMul (Z : Subgroup Lˣ) (H : Subgroup (Matrix.GeneralLinearGroup n L)) :
    Subgroup (Matrix.GeneralLinearGroup n L) where
  carrier := {g | ∃ z ∈ Z, ∃ h ∈ H, g = Matrix.GeneralLinearGroup.scalar n z * h}
  mul_mem' := by
    rintro _ _ ⟨z₁, hz₁, h₁, hh₁, rfl⟩ ⟨z₂, hz₂, h₂, hh₂, rfl⟩
    refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, h₁ * h₂, H.mul_mem hh₁ hh₂, ?_⟩
    rw [map_mul, mul_assoc, ← mul_assoc h₁, (Matrix.GeneralLinearGroup.scalar_commute z₂ h₁).symm]
    group
  one_mem' := ⟨1, Z.one_mem, 1, H.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨z, hz, h, hh, rfl⟩
    refine ⟨z⁻¹, Z.inv_mem hz, h⁻¹, H.inv_mem hh, ?_⟩
    rw [mul_inv_rev, map_inv]
    exact (Commute.inv_inv (Matrix.GeneralLinearGroup.scalar_commute z h : Commute _ _)).eq.symm

theorem mem_subScalarMul {Z : Subgroup Lˣ} {H : Subgroup (Matrix.GeneralLinearGroup n L)}
    {g : Matrix.GeneralLinearGroup n L} :
    g ∈ subScalarMul Z H ↔ ∃ z ∈ Z, ∃ h ∈ H, g = Matrix.GeneralLinearGroup.scalar n z * h :=
  Iff.rfl

theorem le_subScalarMul (Z : Subgroup Lˣ) (H : Subgroup (Matrix.GeneralLinearGroup n L)) :
    H ≤ subScalarMul Z H :=
  fun h hh => ⟨1, Z.one_mem, h, hh, by simp⟩

theorem scalar_mem_subScalarMul (Z : Subgroup Lˣ) (H : Subgroup (Matrix.GeneralLinearGroup n L))
    {z : Lˣ} (hz : z ∈ Z) : Matrix.GeneralLinearGroup.scalar n z ∈ subScalarMul Z H :=
  ⟨z, hz, 1, H.one_mem, by simp⟩

end SubScalarMul

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} {b : Module.Basis (Fin d) F E} (hb : IsIntegralBasis b)
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
  (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)

include hb hϖ hϖ' hϖϖ in
/-- **Restriction of `ψ_β`.** -/
theorem betaChar_restriction {m : ℕ} (ζ : Matrix (Fin m) (Fin m) 𝒪[E]) (a : ℕ)
    (ψ : AddChar F Circle) (hψ : ∀ t ∈ maximalIdealInField 𝒪[F] F, ψ t = 1)
    {k : GeneralLinear m E} (hk : k ∈ principalCongruence (n := Fin m) hϖ' a) :
    betaChar hϖ a ψ hψ _
        (smul_mem_powerLattice_neg (hb.restrictionIntegral m ζ) ϖ ((1 : ℤ) - 2 * a))
        ⟨restrictionEmbedding b m k,
          (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a k).2 hk⟩ =
      betaChar hϖ' a (traceAddChar ψ) (hb.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ) _
        (smul_mem_powerLattice_neg ζ ϖ' ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ := by
  rw [betaChar_apply, betaChar_apply, traceAddChar_apply,
    ← AuxiliaryTransfer.trace_restrictionMatrixAlgHom b]
  congr 2
  have hβ : restrictionMatrixAlgHom b m
      (((ϖ' : E) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[E].subtype) =
      ((ϖ : F) ^ ((1 : ℤ) - 2 * a)) • (hb.restrictionIntegral m ζ).map 𝒪[F].subtype := by
    rw [hϖϖ, ← map_zpow₀, algebraMap_smul, map_smul, hb.restrictionIntegral_map]
  rw [map_mul, hβ, map_sub, map_one, ← restrictionEmbedding_val]

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
include hb hϖ hϖϖ in
/-- Multiplying by a matrix `≡ 1` modulo `ϖ'^a`, `a ≥ 1`, does not change the residue of the
restriction. -/
theorem restrictionIntegral_mul_residue {m : ℕ} (ζ : Matrix (Fin m) (Fin m) 𝒪[E])
    {a : ℕ} (ha : 1 ≤ a) {k₀ B : Matrix (Fin m) (Fin m) 𝒪[E]} (hk : k₀ - 1 = ϖ' ^ a • B) :
    (hb.restrictionIntegral m (ζ * k₀)).map (IsLocalRing.residue 𝒪[F]) =
      (hb.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F]) := by
  obtain ⟨W, hW⟩ := (hb.restrictionIntegral_eq_smul_iff hϖ hϖϖ a _).2 ⟨B, hk⟩
  have hr : IsLocalRing.residue 𝒪[F] ϖ = 0 :=
    ((residueData_of_irreducible hϖ).map_eq_zero_iff ϖ).2 dvd_rfl
  have h1 : (hb.restrictionIntegral m k₀).map (IsLocalRing.residue 𝒪[F]) = 1 := by
    have h2 : hb.restrictionIntegral m k₀ = 1 + ϖ ^ a • W := by
      rw [← hW, map_sub, map_one]
      abel
    rw [h2, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    have : (ϖ ^ a • W).map (IsLocalRing.residue 𝒪[F]) = 0 := by
      ext i j
      simp [hr, zero_pow (by omega : a ≠ 0)]
    rw [this, add_zero]
  rw [map_mul, Matrix.map_mul, h1, mul_one]

end Langlands.BaseChange.ResidueRigidity
