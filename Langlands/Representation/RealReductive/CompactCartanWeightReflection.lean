import Langlands.Representation.RealReductive.CompactCartanHighestWeightQuotient

/-! # Reflection of compact Cartan weights in a locally nilpotent root string -/

noncomputable section

open LieAlgebra Langlands.Archimedean

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

/-- The occurring Cartan weights of a compact Lie algebra action. -/
def compactCartanKWeights (h𝔱 : R.IsCompactCartan 𝔱) (d : K →ₗ⁅ℂ⁆ Module.End ℂ V) : Set W :=
  {μ | R.compactCartanKWeightSpace h𝔱 d μ ≠ ⊥}

theorem mem_compactCartanKWeights (h𝔱 : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {μ : W} :
    μ ∈ R.compactCartanKWeights h𝔱 d ↔
      ∃ x ∈ R.compactCartanKWeightSpace h𝔱 d μ, x ≠ 0 :=
  Submodule.ne_bot_iff _

private theorem compactCartanWeight_add_nsmul_imaginary {μ α : W}
    (hμ : ∀ X : 𝔱, (μ X).re = 0) (hα : ∀ X : 𝔱, (α X).re = 0) (n : ℕ) :
    ∀ X : 𝔱, ((μ + n • α) X).re = 0 := by
  intro X
  let r : W →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.applyₗ X)
  change r (μ + n • α) = 0
  rw [map_add, map_nsmul, show r μ = 0 from hμ X, show r α = 0 from hα X,
    nsmul_zero, add_zero]

/-- A negative coroot weight reflects to an occurring weight by a positive
integral multiple of the root when both root operators are locally nilpotent. -/
theorem compactCartanReflectWeight_mem_kWeights_of_neg (h𝔱 : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {α μ : W} (hα : R.IsRoot 𝔱 α)
    (hμ : μ ∈ R.compactCartanKWeights h𝔱 d) (him : ∀ X : 𝔱, (μ X).re = 0)
    {E F : K} (hE : (E : L) ∈ R.rootSpace 𝔱 α) (hF : (F : L) ∈ R.rootSpace 𝔱 (-α))
    (ht : IsSl2Triple (R.complexCartanInKEquiv h𝔱 (R.compactCartanCorootElement α) : K) E F)
    (hENil : ∀ y : V, ∃ i : ℕ, (d E ^ i) y = 0)
    (hFNil : ∀ y : V, ∃ i : ℕ, (d F ^ i) y = 0)
    (hc : R.compactCartanCorootEvaluation α μ < 0) :
    ∃ k : ℕ, 0 < k ∧ R.compactCartanCorootEvaluation α μ = -(k : ℝ) ∧
      R.compactCartanReflectWeight α μ ∈ R.compactCartanKWeights h𝔱 d := by
  obtain ⟨x, hx, hx₀⟩ := (R.mem_compactCartanKWeights h𝔱).mp hμ
  obtain ⟨q, hq, hq'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => (d F ^ i) x = 0) (by simpa using hx₀) (hFNil x)
  let y := (d F ^ q) x
  let τ := μ + q • (-α)
  let c := R.compactCartanCorootEvaluation α
  have hy : y ∈ R.compactCartanKWeightSpace h𝔱 d τ :=
    R.pow_mem_compactCartanKWeightSpace h𝔱 d hF hx q
  have heval : c τ = c μ - 2 * q := by
    simp only [τ, map_add, map_nsmul, map_neg, c,
      R.compactCartanCorootEvaluation_self h𝔱 hα, nsmul_eq_mul]
    ring
  have hτim : ∀ X : 𝔱, (τ X).re = 0 :=
    compactCartanWeight_add_nsmul_imaginary R him
      (fun X => by simp [(compactCartanRootNegation R 𝔱 h𝔱 α hα).1 X]) q
  let : LieRingModule (Module.End ℂ V) V := LieRingModule.ofAssociativeModule
  let : LieModule ℂ (Module.End ℂ V) V := LieModule.ofAssociativeModule
  let : LieRingModule K V := LieRingModule.compLieHom V d
  let : LieModule ℂ K V := LieModule.compLieHom V d
  have hp : ht.symm.HasPrimitiveVectorWith y (((2 : ℝ) * q - c μ : ℝ) : ℂ) := by
    refine ⟨hq, ?_, ?_⟩
    · change d (-(R.complexCartanInKEquiv h𝔱 (R.compactCartanCorootElement α) : K)) y = _
      rw [map_neg, LinearMap.neg_apply, (R.mem_compactCartanKWeightSpace_iff_complex h𝔱).mp hy,
        ← neg_smul, R.compactCartanForm_corootElement h𝔱 hα hτim]
      change (-((c τ : ℝ) : ℂ)) • y = _
      rw [heval, ← Complex.ofReal_neg, neg_sub]
    · change d F ((d F ^ q) x) = 0
      rw [← Module.End.mul_apply, ← pow_succ']
      exact hq'
  obtain ⟨m, hm⟩ := sl2PrimitiveWeight_exists_nat_of_lowering_pow_eq_zero hp (hENil y)
  have hmR : 2 * (q : ℝ) - c μ = (m : ℝ) := by simpa using congrArg Complex.re hm
  have hq₂ : 2 * q < m := by
    exact_mod_cast (show (2 : ℝ) * q < (m : ℝ) by linarith)
  let k := m - 2 * q
  have hk : 0 < k := Nat.sub_pos_of_lt hq₂
  have hkR : c μ = -(k : ℝ) := by
    change c μ = -((m - 2 * q : ℕ) : ℝ)
    rw [Nat.cast_sub hq₂.le, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hnz : (d E ^ (m - q)) y ≠ 0 :=
    hp.pow_toEnd_f_ne_zero_of_eq_nat hm (Nat.sub_le m q)
  have hw := R.pow_mem_compactCartanKWeightSpace h𝔱 d hE hy (m - q)
  have hshift : τ + (m - q) • α = R.compactCartanReflectWeight α μ := by
    have he : m - q = q + k := by omega
    rw [R.compactCartanReflectWeight_apply, show R.compactCartanCorootEvaluation α μ = _ from hkR,
      neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul, he, add_nsmul]
    dsimp only [τ]
    rw [smul_neg]
    abel
  exact ⟨k, hk, hkR, (R.mem_compactCartanKWeights h𝔱).mpr ⟨_, hshift ▸ hw, hnz⟩⟩

/-- The compact Cartan pairing is invariant on the diagonal under a root reflection. -/
theorem compactCartanWeightPairing_reflect_self (h𝔱 : R.IsCompactCartan 𝔱)
    {α : W} (hα : R.IsRoot 𝔱 α) (μ : W) :
    R.compactCartanWeightPairing 𝔱 h𝔱 (R.compactCartanReflectWeight α μ)
      (R.compactCartanReflectWeight α μ) = R.compactCartanWeightPairing 𝔱 h𝔱 μ μ := by
  let B := R.compactCartanWeightPairing 𝔱 h𝔱
  let c := R.compactCartanCorootEvaluation α μ
  have hpos : 0 < B α α := R.compactCartanWeightPairing_self_pos 𝔱 h𝔱
    (compactCartanRootNegation R 𝔱 h𝔱 α hα).1 hα.1
  have hc : c * B α α = 2 * B μ α := by
    simp only [B, c, R.compactCartanWeightPairing_eq_rootPairing, R.compactCartanCorootEvaluation_apply]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by simpa only
      [B, R.compactCartanWeightPairing_eq_rootPairing] using hpos.ne')]
  change B (R.compactCartanReflectWeight α μ) (R.compactCartanReflectWeight α μ) = B μ μ
  rw [R.compactCartanReflectWeight_apply]
  change B (μ - c • α) (μ - c • α) = B μ μ
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    show B α μ = B μ α from R.compactCartanWeightPairing_comm 𝔱 h𝔱 α μ]
  linear_combination c * hc

end Langlands.RealReductive.RealReductiveGroup
