import Langlands.BaseChange.AuxiliaryLocalRigidity
import Langlands.BushnellKutzko.CorestrictionLatticeDual
import Mathlib.Algebra.Group.AddChar

/-!
# Trace duality for the standard lattices and the intertwining criterion

Over a nonarchimedean local field `K` with ring of integers `O` and uniformizer `ϖ`, let
`P_k = ϖ^k M_n(O)` for `k ∈ ℤ`. With respect to the pairing `(D, Y) ↦ tr(D Y)` with values
modulo `ϖ O`, the dual of `P_k` is contained in `P_{1-k}`, and the dual of `P_a ∩ x⁻¹ P_a x`
is contained in `P_{1-a} + x⁻¹ P_{1-a} x`. Combined with `rigid_supportSet`, this gives the
intertwining criterion `exists_scalar_mul_mem_inducingCore_of_intertwines`. Its hypotheses:
the index type `n` is nonempty (positive rank), the level is `a ≥ 1`, the reduction of
`ζ ∈ M_n(O)` modulo `ϖ` satisfies `IsRigidResidue`, `β = ϖ^{1-2a} ζ`, and the additive
character `ψ` of `K` is nontrivial on `O`. Under these hypotheses, every `x ∈ GL_n(K)`
satisfying the intertwining identity of `1 + Y ↦ ψ(tr(β Y))` on `1 + P_a` lies in
`Kˣ · inducingCore`. The residue hypothesis cannot be dropped: for `ζ = 0` the identity holds
for every `x`, and for `n` of size at least two `diag(ϖ, 1, …, 1)` does not lie in
`Kˣ · inducingCore`.
-/

noncomputable section

open Polynomial ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The lattice `ϖ^k M_n(O)` in `M_n(K)`, for an integer `k`. -/
def powerLattice (ϖ : 𝒪[K]) (k : ℤ) : Submodule 𝒪[K] (Matrix n n K) where
  carrier := {Y | ∀ i j, ∃ c : 𝒪[K], Y i j = (ϖ : K) ^ k * c}
  add_mem' := by
    intro Y₁ Y₂ h₁ h₂ i j
    obtain ⟨c₁, hc₁⟩ := h₁ i j
    obtain ⟨c₂, hc₂⟩ := h₂ i j
    exact ⟨c₁ + c₂, by simp [hc₁, hc₂, mul_add]⟩
  zero_mem' := fun i j => ⟨0, by simp⟩
  smul_mem' := by
    intro c Y h i j
    obtain ⟨d, hd⟩ := h i j
    refine ⟨c * d, ?_⟩
    change (c : K) * Y i j = _
    rw [hd]
    push_cast
    ring

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype n] [DecidableEq n] in
theorem mem_powerLattice {ϖ : 𝒪[K]} {k : ℤ} {Y : Matrix n n K} :
    Y ∈ powerLattice ϖ k ↔ ∀ i j, ∃ c : 𝒪[K], Y i j = (ϖ : K) ^ k * c :=
  Iff.rfl

/-- The trace dual of an `O`-submodule of `M_n(K)`: the `D` with `tr(D Y) ∈ ϖ O` for all `Y`. -/
def traceDual (M : Submodule 𝒪[K] (Matrix n n K)) : Submodule 𝒪[K] (Matrix n n K) where
  carrier := {D | ∀ Y ∈ M, (D * Y).trace ∈ maximalIdealInField 𝒪[K] K}
  add_mem' := by
    intro D₁ D₂ h₁ h₂ Y hY
    obtain ⟨a₁, ha₁, e₁⟩ := h₁ Y hY
    obtain ⟨a₂, ha₂, e₂⟩ := h₂ Y hY
    refine ⟨a₁ + a₂, Ideal.add_mem _ ha₁ ha₂, ?_⟩
    rw [add_mul, Matrix.trace_add, ← e₁, ← e₂, map_add]
  zero_mem' := fun Y _ => ⟨0, Ideal.zero_mem _, by simp⟩
  smul_mem' := by
    intro c D h Y hY
    obtain ⟨a, ha, e⟩ := h Y hY
    refine ⟨c * a, Ideal.mul_mem_left _ c ha, ?_⟩
    rw [Matrix.smul_mul, Matrix.trace_smul, ← e, map_mul, Algebra.smul_def]

theorem mem_traceDual {M : Submodule 𝒪[K] (Matrix n n K)} {D : Matrix n n K} :
    D ∈ traceDual M ↔ ∀ Y ∈ M, (D * Y).trace ∈ maximalIdealInField 𝒪[K] K :=
  Iff.rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype n] in
theorem single_mem_powerLattice (ϖ : 𝒪[K]) (k : ℤ) (i j : n) (c : 𝒪[K]) :
    Matrix.single i j ((ϖ : K) ^ k * c) ∈ powerLattice ϖ k := by
  intro i' j'
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨c, by simp⟩
  · refine ⟨0, ?_⟩
    rw [Matrix.single_apply, ite_eq_right_iff.2 (fun h' => absurd h' (by tauto))]
    simp

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem powerLattice_eq_span (ϖ : 𝒪[K]) (k : ℤ) :
    powerLattice (n := n) ϖ k =
      Submodule.span 𝒪[K] (Set.range fun p : n × n => Matrix.single p.1 p.2 ((ϖ : K) ^ k)) := by
  apply le_antisymm
  · intro Y hY
    choose c hc using hY
    rw [Matrix.matrix_eq_sum_single Y]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have : Matrix.single i j (Y i j) = c i j • Matrix.single i j ((ϖ : K) ^ k) := by
      rw [hc i j, Matrix.smul_single]
      congr 1
      change (ϖ : K) ^ k * (c i j : K) = (c i j : K) * (ϖ : K) ^ k
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    simpa using single_mem_powerLattice ϖ k p.1 p.2 1

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem powerLattice_fg (ϖ : 𝒪[K]) (k : ℤ) : (powerLattice (n := n) ϖ k).FG := by
  rw [powerLattice_eq_span]
  exact Submodule.fg_span (Set.finite_range _)

/-- The dual of `ϖ^k M_n(O)` is contained in `ϖ^{1-k} M_n(O)`. -/
theorem traceDual_powerLattice_le {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (k : ℤ) :
    traceDual (powerLattice (n := n) ϖ k) ≤ powerLattice ϖ (1 - k) := by
  intro D hD i j
  have hϖK : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h1 := hD _ (single_mem_powerLattice ϖ k j i 1)
  rw [Matrix.trace_mul_single, mem_maximalIdealInField_iff hϖ] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  change (ϖ : K) * (c : K) = D i j * ((ϖ : K) ^ k * ((1 : 𝒪[K]) : K)) at hc
  rw [OneMemClass.coe_one, mul_one] at hc
  rw [zpow_sub₀ hϖK, zpow_one, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero k hϖK), hc]

/-- Conjugation `Y ↦ x⁻¹ Y x` as an `O`-linear equivalence of `M_n(K)`. -/
def conjEquiv (x : Matrix.GeneralLinearGroup n K) : Matrix n n K ≃ₗ[𝒪[K]] Matrix n n K where
  toFun Y := (x⁻¹ : Matrix.GeneralLinearGroup n K) * Y * x
  invFun Y := x * Y * (x⁻¹ : Matrix.GeneralLinearGroup n K)
  map_add' Y Z := by rw [mul_add, add_mul]
  map_smul' c Y := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  left_inv Y := by
    simp only [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, one_mul]
    rw [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, mul_one]
  right_inv Y := by
    simp only [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, one_mul]
    rw [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, mul_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem conjEquiv_apply (x : Matrix.GeneralLinearGroup n K) (Y : Matrix n n K) :
    conjEquiv x Y = (x⁻¹ : Matrix.GeneralLinearGroup n K) * Y * x :=
  rfl

theorem traceDual_map_conjEquiv_le (x : Matrix.GeneralLinearGroup n K)
    (M : Submodule 𝒪[K] (Matrix n n K)) :
    traceDual (M.map (conjEquiv x).toLinearMap) ≤
      (traceDual M).map (conjEquiv x).toLinearMap := by
  intro D hD
  refine ⟨(conjEquiv x).symm D, fun Y hY => ?_, (conjEquiv x).apply_symm_apply D⟩
  have h := hD (conjEquiv x Y) (Submodule.mem_map_of_mem hY)
  change ((x : Matrix n n K) * D * (x⁻¹ : Matrix.GeneralLinearGroup n K) * Y).trace ∈ _
  rw [conjEquiv_apply] at h
  rw [show (x : Matrix n n K) * D * ((x⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * Y =
    (x : Matrix n n K) * (D * ((x⁻¹ : Matrix.GeneralLinearGroup n K) * Y * x)) *
      ((x⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) by
      simp only [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, mul_one]]
  rw [Matrix.trace_mul_cycle, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, one_mul]
  exact h

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A `K`-linear form on `M_n(K)` is `Y ↦ tr(Z Y)` for some `Z`. -/
theorem exists_trace_mul_eq (f : Matrix n n K →ₗ[K] K) :
    ∃ Z : Matrix n n K, ∀ Y, f Y = (Z * Y).trace := by
  refine ⟨Matrix.of fun i j => f (Matrix.single j i 1), fun Y => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single j i (Y j i) = Y j i • Matrix.single j i (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- **Duality for an intersection of standard lattices.** If `tr(D Y) ∈ ϖ O` for all
`Y ∈ ϖ^a M_n(O) ∩ x⁻¹ ϖ^a M_n(O) x`, then `D ∈ ϖ^{1-a} M_n(O) + x⁻¹ ϖ^{1-a} M_n(O) x`. -/
theorem mem_sup_of_mem_traceDual_inf {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℤ)
    (x : Matrix.GeneralLinearGroup n K) {D : Matrix n n K}
    (hD : D ∈ traceDual (powerLattice ϖ a ⊓ (powerLattice ϖ a).map (conjEquiv x).toLinearMap)) :
    D ∈ powerLattice ϖ (1 - a) ⊔ (powerLattice ϖ (1 - a)).map (conjEquiv x).toLinearMap := by
  by_contra hDN
  have hfg : (powerLattice (n := n) ϖ (1 - a) ⊔
      (powerLattice ϖ (1 - a)).map (conjEquiv x).toLinearMap).FG :=
    (powerLattice_fg ϖ (1 - a)).sup ((powerLattice_fg ϖ (1 - a)).map _)
  obtain ⟨f, hf, hfD⟩ := separates_fg_submodule (K := K) _ hfg hDN
  obtain ⟨Z, hZ⟩ := exists_trace_mul_eq f
  have hZ1 : Z ∈ traceDual (powerLattice ϖ (1 - a)) := fun W hW => by
    rw [← hZ]
    exact hf W (Submodule.mem_sup_left hW)
  have hZ2 : Z ∈ traceDual ((powerLattice ϖ (1 - a)).map (conjEquiv x).toLinearMap) :=
    fun W hW => by
      rw [← hZ]
      exact hf W (Submodule.mem_sup_right hW)
  have ha' : (1 : ℤ) - (1 - a) = a := by ring
  have hZa : Z ∈ powerLattice ϖ a := by
    have := traceDual_powerLattice_le hϖ (1 - a) hZ1
    rwa [ha'] at this
  have hZb : Z ∈ (powerLattice ϖ a).map (conjEquiv x).toLinearMap := by
    obtain ⟨W, hW, hWZ⟩ := traceDual_map_conjEquiv_le x _ hZ2
    have := traceDual_powerLattice_le hϖ (1 - a) hW
    rw [ha'] at this
    exact ⟨W, this, hWZ⟩
  apply hfD
  rw [hZ, Matrix.trace_mul_comm]
  exact hD Z ⟨hZa, hZb⟩

omit [Fintype n] [DecidableEq n] in
/-- If an additive character `ψ` of `K` is nontrivial on `O` and `ψ(c t) = 1` for all `c ∈ O`,
then `t ∈ ϖ O`. -/
theorem mem_maximalIdealInField_of_forall (ψ : AddChar K ℂ)
    (hψO : ∃ c : 𝒪[K], ψ c ≠ 1) {t : K} (ht : ∀ c : 𝒪[K], ψ (c * t) = 1) :
    t ∈ maximalIdealInField 𝒪[K] K := by
  by_contra hmem
  obtain ⟨c₀, hc₀⟩ := hψO
  have hint := Valuation.integer.integers (valuation K)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hmem ⟨0, Ideal.zero_mem _, by simp⟩
  have hinv : t⁻¹ ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff, map_inv₀]
    by_cases htO : t ∈ 𝒪[K]
    · have hu : IsUnit (⟨t, htO⟩ : 𝒪[K]) := by
        by_contra hnu
        exact hmem ⟨⟨t, htO⟩, (IsLocalRing.mem_maximalIdeal _).2 hnu, rfl⟩
      have h1 : valuation K t = 1 := hint.isUnit_iff_valuation_eq_one.1 hu
      rw [h1, inv_one]
    · rw [Valuation.mem_integer_iff, not_le] at htO
      exact (inv_le_one₀ (lt_trans zero_lt_one htO)).2 htO.le
  apply hc₀
  have := ht (c₀ * ⟨t⁻¹, hinv⟩)
  rwa [Subring.coe_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one] at this

/-- **The intertwining criterion.** Let `n` be nonempty, `a ≥ 1`, let the reduction of
`ζ ∈ M_n(O)` modulo `ϖ` satisfy `IsRigidResidue` (for some `e` and `M`), let `ψ` be an additive
character of `K` nontrivial on `O`, and put `β = ϖ^{1-2a} ζ`. Suppose `x ∈ GL_n(K)` satisfies
`ψ(tr(β x Y x⁻¹)) = ψ(tr(β Y))` for all `Y ∈ ϖ^a M_n(O)` with `x Y x⁻¹ ∈ ϖ^a M_n(O)`. Then
`x = z k` with `z ∈ Kˣ` scalar and `k ∈ inducingCore ζ hϖ a`. -/
theorem exists_scalar_mul_mem_inducingCore_of_intertwines [Nonempty n] {ζ : Matrix n n 𝒪[K]}
    {e M : ℕ} (hζ : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K ℂ)
    (hψO : ∃ c : 𝒪[K], ψ c ≠ 1) (x : Matrix.GeneralLinearGroup n K)
    (hx : ∀ Y ∈ powerLattice ϖ (a : ℤ),
      (x : Matrix n n K) * Y * ((x⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) ∈
          powerLattice ϖ (a : ℤ) →
        ψ ((((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[K].subtype *
          ((x : Matrix n n K) * Y * ((x⁻¹ : Matrix.GeneralLinearGroup n K) :
            Matrix n n K))).trace) =
        ψ ((((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[K].subtype * Y).trace)) :
    ∃ z : Kˣ, ∃ k ∈ inducingCore ζ hϖ a, x = Matrix.GeneralLinearGroup.scalar n z * k := by
  classical
  set sub : 𝒪[K] →+* K := 𝒪[K].subtype with hsub
  have hϖK : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  set ζK := ζ.map sub with hζK
  set β : Matrix n n K := ((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζK with hβ
  set X : Matrix n n K := (x : Matrix n n K)
  set Xi : Matrix n n K := ((x⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)
  have hXXi : X * Xi = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hXiX : Xi * X = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  set D : Matrix n n K := Xi * β * X - β with hD
  -- `D` is in the trace dual of the intersection
  have hDdual : D ∈ traceDual (powerLattice ϖ (a : ℤ) ⊓
      (powerLattice ϖ (a : ℤ)).map (conjEquiv x).toLinearMap) := by
    intro Y hY
    obtain ⟨hY1, W, hW, hWY⟩ := hY
    have hconj : X * Y * Xi = W := by
      rw [← hWY]
      change X * (Xi * W * X) * Xi = W
      simp only [← mul_assoc]
      rw [hXXi, one_mul, mul_assoc, hXXi, mul_one]
    refine mem_maximalIdealInField_of_forall ψ hψO fun c => ?_
    have hcY : (c : 𝒪[K]) • Y ∈ powerLattice ϖ (a : ℤ) := Submodule.smul_mem _ c hY1
    have hcconj : X * ((c : 𝒪[K]) • Y) * Xi ∈ powerLattice ϖ (a : ℤ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
      exact Submodule.smul_mem _ c hW
    have key := hx _ hcY hcconj
    have htr : (D * ((c : 𝒪[K]) • Y)).trace =
        (β * (X * ((c : 𝒪[K]) • Y) * Xi)).trace - (β * ((c : 𝒪[K]) • Y)).trace := by
      rw [hD, sub_mul, Matrix.trace_sub]
      congr 1
      rw [show Xi * β * X * ((c : 𝒪[K]) • Y) = Xi * (β * (X * ((c : 𝒪[K]) • Y))) by
        simp only [mul_assoc], Matrix.trace_mul_comm Xi, mul_assoc, mul_assoc]
    have hcs : ((c : K) * (D * Y).trace) = (D * ((c : 𝒪[K]) • Y)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul]
      rfl
    rw [hcs, htr, AddChar.map_sub_eq_div, key]
    refine div_self fun h0 => ?_
    have h3 := ψ.map_add_eq_mul (β * ((c : 𝒪[K]) • Y)).trace (-(β * ((c : 𝒪[K]) • Y)).trace)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at h3
    exact one_ne_zero h3
  -- duality
  obtain ⟨A, hA, Bc, ⟨B, hB, rfl⟩, hAB⟩ := Submodule.mem_sup.1
    (mem_sup_of_mem_traceDual_inf hϖ (a : ℤ) x hDdual)
  have hBconj : conjEquiv x B = Xi * B * X := rfl
  -- `Xi (β - B) X = β + A`
  have hmain : Xi * (β - B) * X = β + A := by
    have h1 : Xi * β * X - β = A + Xi * B * X := by
      rw [← hBconj, ← hD]
      exact hAB.symm
    rw [mul_sub, sub_mul]
    rw [sub_eq_iff_eq_add] at h1 ⊢
    rw [h1]
    abel
  -- rescale by `ϖ^{2a-1}`
  set s : K := (ϖ : K) ^ ((2 : ℤ) * a - 1) with hs
  have hsβ : s • β = ζK := by
    rw [hβ, smul_smul, ← zpow_add₀ hϖK]
    rw [show (2 : ℤ) * a - 1 + (1 - 2 * a) = 0 by ring, zpow_zero, one_smul]
  have hscale : ∀ C ∈ powerLattice ϖ ((1 : ℤ) - a), ∃ C' : Matrix n n 𝒪[K],
      s • C = (ϖ ^ a • C').map sub := by
    intro C hC
    choose c hc using hC
    refine ⟨Matrix.of c, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, hc i j, hs]
    rw [← mul_assoc, ← zpow_add₀ hϖK, show (2 : ℤ) * a - 1 + (1 - a) = a by ring,
      zpow_natCast]
    simp [hsub]
  obtain ⟨A', hA'⟩ := hscale A hA
  obtain ⟨B', hB'⟩ := hscale B hB
  set y₁ : Matrix n n 𝒪[K] := ζ - ϖ ^ a • B' with hy₁
  set y₂ : Matrix n n 𝒪[K] := ζ + ϖ ^ a • A' with hy₂
  have hy₁c : y₁ - ((1 : 𝒪[K]ˣ) : 𝒪[K]) • ζ = ϖ ^ a • (-B') := by
    rw [hy₁, Units.val_one, one_smul, smul_neg]; abel
  have hy₂c : y₂ - ((1 : 𝒪[K]ˣ) : 𝒪[K]) • ζ = ϖ ^ a • A' := by
    rw [hy₂, Units.val_one, one_smul]; abel
  have hconjK : Xi * y₁.map sub * X = y₂.map sub := by
    have h2 := congrArg (fun C => s • C) hmain
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_sub, smul_add, hsβ, hA', hB'] at h2
    rw [hy₁, hy₂, Matrix.map_sub _ (map_sub sub), Matrix.map_add _ (map_add sub)]
    exact h2
  have hu₁ : IsUnit (y₁.map sub) :=
    (isUnit_of_congr hϖ ha hζ 1 hy₁c).map sub.mapMatrix
  set S₁ : Matrix.GeneralLinearGroup n K := hu₁.unit
  have hS₁ : S₁ ∈ supportSet ζ ϖ a :=
    ⟨1, y₁, 1, -B', by rw [IsUnit.unit_spec, Units.val_one, one_smul], hy₁c⟩
  have hS₂ : x⁻¹ * S₁ * x ∈ supportSet ζ ϖ a := by
    refine ⟨1, y₂, 1, A', ?_, hy₂c⟩
    rw [Units.val_one, one_smul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, IsUnit.unit_spec]
    exact hconjK
  exact rigid_supportSet hζ hϖ ha hS₁ x hS₂

end Langlands.BaseChange.ResidueRigidity
