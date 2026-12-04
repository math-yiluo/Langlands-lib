import Langlands.BaseChange.AuxiliaryInducingGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The character `ψ_β` of the principal congruence subgroup

Let `K` be a nonarchimedean local field with ring of integers `O` and uniformizer `ϖ`, let `ψ`
be an additive character of `K` with values in the unit circle, trivial on `ϖ O`, and let
`β ∈ ϖ^{1-2a} M_n(O)` with `a ≥ 1`. Then `k ↦ ψ(tr(β (k - 1)))` is a character `ψ_β` of
`K_a = 1 + ϖ^a M_n(O)` (Henniart–Herb, Appendix A.1, printed p. 185). For `β = ϖ^{1-2a} ζ`,
where the reduction of `ζ` satisfies `IsRigidResidue` and `ψ` is nontrivial on `O`, an element
of `GL_n(K)` intertwining `ψ_β` lies in the inducing group, by
`exists_scalar_mul_mem_inducingCore_of_intertwines`.
-/

noncomputable section

open Polynomial ValuativeRel Topology Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : Type v} [Fintype n] [DecidableEq n]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq n] in
theorem mul_mem_powerLattice {ϖ : 𝒪[K]} (hϖ0 : (ϖ : K) ≠ 0) {k l : ℤ} {Y Y' : Matrix n n K}
    (hY : Y ∈ powerLattice ϖ k) (hY' : Y' ∈ powerLattice ϖ l) :
    Y * Y' ∈ powerLattice ϖ (k + l) := by
  choose c hc using hY
  choose c' hc' using hY'
  intro i j
  refine ⟨∑ m, c i m * c' m j, ?_⟩
  rw [Matrix.mul_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc, hc', zpow_add₀ hϖ0]
  ring

omit [DecidableEq n] in
theorem trace_mul_mem_of_mem_powerLattice {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {k : ℤ}
    {D Y : Matrix n n K} (hD : D ∈ powerLattice ϖ (1 - k)) (hY : Y ∈ powerLattice ϖ k) :
    (D * Y).trace ∈ maximalIdealInField 𝒪[K] K := by
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h1 := mul_mem_powerLattice hϖ0 hD hY
  rw [show (1 : ℤ) - k + k = 1 by ring] at h1
  choose c hc using h1
  rw [mem_maximalIdealInField_iff hϖ]
  refine ⟨∑ i, c i i, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag, hc, zpow_one]
  push_cast
  rw [Finset.mul_sum]
  rfl

theorem sub_one_mem_of_mem_principalCongruence {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : ℕ}
    {k : Matrix.GeneralLinearGroup n K} (hk : k ∈ principalCongruence (n := n) hϖ a) :
    (k : Matrix n n K) - 1 ∈ powerLattice ϖ (a : ℤ) := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hk
  rw [MonoidHom.mem_ker] at hg
  obtain ⟨B, hB⟩ := (map_eq_zero_iff_exists_smul a ((g : Matrix n n 𝒪[K]) - 1)).1 (by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    have := congrArg (fun x : Matrix.GeneralLinearGroup n (𝒪[K] ⧸ levelIdeal ϖ a) =>
      (x : Matrix n n (𝒪[K] ⧸ levelIdeal ϖ a))) hg
    simp only [Matrix.GeneralLinearGroup.coe_one] at this
    rw [← this]
    exact sub_self _)
  intro i j
  refine ⟨B i j, ?_⟩
  have h1 := congrArg (fun x : 𝒪[K] => (x : K)) (congrFun (congrFun hB i) j)
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [integralMap_val]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, zpow_natCast]
  split_ifs at h1 ⊢ <;> push_cast at h1 ⊢ <;> linear_combination h1

theorem exists_mem_principalCongruence_of_mem_powerLattice {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {a : ℕ} (ha : 1 ≤ a) {Y : Matrix n n K} (hY : Y ∈ powerLattice ϖ (a : ℤ)) :
    ∃ h ∈ principalCongruence (n := n) hϖ a, (h : Matrix n n K) = 1 + Y := by
  have hR := residueData_of_irreducible hϖ
  choose c hc using hY
  set Y' : Matrix n n 𝒪[K] := Matrix.of c
  set g₀ : Matrix n n 𝒪[K] := 1 + ϖ ^ a • Y'
  have hg₀r : g₀.map (IsLocalRing.residue 𝒪[K]) = 1 := by
    have h1 := map_smul_pow_eq_zero hR ha Y'
    rw [Matrix.map_add _ (map_add _), h1, add_zero, Matrix.map_one _ (map_zero _) (map_one _)]
  have hg₀u : IsUnit g₀ := isUnit_of_isUnit_map hR (by rw [hg₀r]; exact isUnit_one)
  set g : Matrix.GeneralLinearGroup n 𝒪[K] := hg₀u.unit
  have hgker : g ∈ (Matrix.GeneralLinearGroup.map (n := n)
      (Ideal.Quotient.mk (levelIdeal ϖ a))).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change g₀.map (Ideal.Quotient.mk (levelIdeal ϖ a)) = 1
    have h1 := (map_eq_zero_iff_exists_smul (ϖ := ϖ) a (g₀ - 1)).2 ⟨Y', by simp [g₀]⟩
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      sub_eq_zero] at h1
    exact h1
  refine ⟨integralMap g, Subgroup.mem_map_of_mem _ hgker, ?_⟩
  rw [integralMap_val]
  change g₀.map 𝒪[K].subtype = 1 + Y
  ext i j
  simp only [g₀, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Y', Matrix.of_apply, hc i j, zpow_natCast]
  split_ifs <;> simp

/-- The character `ψ_β : 1 + Y ↦ ψ(tr(β Y))` of `K_a`, for `β ∈ ϖ^{1-2a} M_n(O)` and `ψ`
trivial on `ϖ O`. -/
def betaChar {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (β : Matrix n n K)
    (hβ : β ∈ powerLattice ϖ ((1 : ℤ) - 2 * a)) :
    principalCongruence (n := n) hϖ a →* Circle where
  toFun k := ψ ((β * ((k : Matrix.GeneralLinearGroup n K) - 1)).trace)
  map_one' := by simp
  map_mul' k k' := by
    have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    set A : Matrix n n K := ((k : Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1
    set A' : Matrix n n K := ((k' : Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1
    have e : (((k * k' : principalCongruence (n := n) hϖ a) : Matrix.GeneralLinearGroup n K) :
        Matrix n n K) - 1 = A + A' + A * A' := by
      have hm : (((k * k' : principalCongruence (n := n) hϖ a) : Matrix.GeneralLinearGroup n K) :
          Matrix n n K) = ((k : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
            ((k' : Matrix.GeneralLinearGroup n K) : Matrix n n K) := rfl
      rw [hm]
      simp only [A, A']
      noncomm_ring
    have hA : A ∈ powerLattice ϖ (a : ℤ) := sub_one_mem_of_mem_principalCongruence hϖ k.2
    have hA' : A' ∈ powerLattice ϖ (a : ℤ) := sub_one_mem_of_mem_principalCongruence hϖ k'.2
    have hAA : A * A' ∈ powerLattice ϖ (2 * a : ℤ) := by
      have := mul_mem_powerLattice hϖ0 hA hA'
      rwa [show (a : ℤ) + a = 2 * a by ring] at this
    have h3 : ψ ((β * (A * A')).trace) = 1 := by
      apply hψ
      have hβ' : β ∈ powerLattice ϖ (1 - (2 * a : ℤ)) := hβ
      exact trace_mul_mem_of_mem_powerLattice hϖ hβ' hAA
    change ψ ((β * ((((k * k' : principalCongruence (n := n) hϖ a) :
      Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1)).trace) =
        ψ ((β * A).trace) * ψ ((β * A').trace)
    rw [e, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, h3, mul_one]

theorem betaChar_apply {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (β : Matrix n n K)
    (hβ : β ∈ powerLattice ϖ ((1 : ℤ) - 2 * a)) (k : principalCongruence (n := n) hϖ a) :
    betaChar hϖ a ψ hψ β hβ k =
      ψ ((β * ((k : Matrix.GeneralLinearGroup n K) - 1)).trace) :=
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype n] [DecidableEq n] in
theorem smul_mem_powerLattice_neg (ζ : Matrix n n 𝒪[K]) (ϖ : 𝒪[K]) (k : ℤ) :
    ((ϖ : K) ^ k) • ζ.map 𝒪[K].subtype ∈ powerLattice ϖ k := by
  intro i j
  exact ⟨ζ i j, rfl⟩

/-- **Group form of the intertwining criterion.** An element of `GL_n(K)` intertwining the
character `ψ_β` of `K_a`, with `β = ϖ^{1-2a} ζ`, lies in the inducing group. -/
theorem mem_inducingGroup_of_intertwines [Nonempty n] {ζ : Matrix n n 𝒪[K]} {e M : ℕ}
    (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (hψO : ∃ c : 𝒪[K], ψ c ≠ 1)
    (x : Matrix.GeneralLinearGroup n K)
    (hx : ∀ (h : principalCongruence (n := n) hϖ a)
      (hh : x * (h : Matrix.GeneralLinearGroup n K) * x⁻¹ ∈ principalCongruence (n := n) hϖ a),
      betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨_, hh⟩ =
        betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) h) :
    x ∈ inducingGroup ζ hϖ a := by
  set ψC : AddChar K ℂ := Circle.coeHom.compAddChar ψ with hψC
  have hψCO : ∃ c : 𝒪[K], ψC c ≠ 1 := by
    obtain ⟨c, hc⟩ := hψO
    refine ⟨c, fun h => hc ?_⟩
    have h' : ((ψ c : Circle) : ℂ) = ((1 : Circle) : ℂ) := h
    exact Subtype.ext h'
  obtain ⟨z, k, hk, hxk⟩ := exists_scalar_mul_mem_inducingCore_of_intertwines hζ hϖ ha ψC hψCO x
    (by
      intro Y hY hXY
      obtain ⟨h, hh, hhY⟩ := exists_mem_principalCongruence_of_mem_powerLattice hϖ ha hY
      obtain ⟨h', hh', hh'Y⟩ := exists_mem_principalCongruence_of_mem_powerLattice hϖ ha hXY
      have hconj : x * h * x⁻¹ = h' := by
        apply Units.ext
        rw [hh'Y, Units.val_mul, Units.val_mul, hhY, mul_add, add_mul, mul_one,
          ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have key := hx ⟨h, hh⟩ (hconj ▸ hh')
      rw [betaChar_apply, betaChar_apply] at key
      have key' : ψ ((((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[K].subtype *
          (((x * h * x⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1)).trace) =
          ψ ((((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[K].subtype *
          ((h : Matrix n n K) - 1)).trace) := key
      rw [hconj, hh'Y, hhY, add_sub_cancel_left, add_sub_cancel_left] at key'
      exact congrArg (fun c : Circle => (c : ℂ)) key')
  exact ⟨z, k, hk, hxk⟩

end Langlands.BaseChange.ResidueRigidity
