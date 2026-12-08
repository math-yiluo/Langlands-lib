import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-! # Contraction by the exponential of a self-adjoint element -/

set_option autoImplicit false

noncomputable section

open Filter NormedSpace
open scoped Topology ContDiff

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

section Conjugation

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- Conjugation by a unit, acting linearly on the ambient algebra. -/
def unitConjugation (q : 𝔸ˣ) : 𝔸 →ₗ[ℝ] 𝔸 where
  toFun x := (q : 𝔸) * x * ↑q⁻¹
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' t x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

@[simp] theorem unitConjugation_apply (q : 𝔸ˣ) (x : 𝔸) :
    unitConjugation q x = (q : 𝔸) * x * ↑q⁻¹ := rfl

@[simp] theorem unitConjugation_one (q : 𝔸ˣ) : unitConjugation q (1 : 𝔸) = 1 := by
  simp

theorem unitConjugation_mul (q : 𝔸ˣ) (x y : 𝔸) :
    unitConjugation q (x * y) = unitConjugation q x * unitConjugation q y := by
  simp [mul_assoc, ← mul_assoc (↑q⁻¹ : 𝔸) (q : 𝔸)]

theorem unitConjugation_comp (p q : 𝔸ˣ) (x : 𝔸) :
    unitConjugation p (unitConjugation q x) = unitConjugation (p * q) x := by
  simp [mul_assoc]

@[simp] theorem unitConjugation_inv_apply (q : 𝔸ˣ) (x : 𝔸) :
    unitConjugation q⁻¹ (unitConjugation q x) = x := by
  rw [unitConjugation_comp, inv_mul_cancel]
  simp

@[simp] theorem unitConjugation_apply_inv (q : 𝔸ˣ) (x : 𝔸) :
    unitConjugation q (unitConjugation q⁻¹ x) = x := by
  simpa only [inv_inv] using unitConjugation_inv_apply q⁻¹ x

/-- Conjugation fixes elements commuting with the conjugating unit. -/
theorem unitConjugation_eq_self {q : 𝔸ˣ} {x : 𝔸} (hx : Commute (q : 𝔸) x) :
    unitConjugation q x = x := by
  rw [unitConjugation_apply, hx.eq, mul_assoc, Units.mul_inv, mul_one]

private theorem unitConjugation_inv_eq_self {q : 𝔸ˣ} {x : 𝔸} (hx : Commute (q : 𝔸) x) :
    unitConjugation q⁻¹ x = x := by
  nth_rewrite 1 [← unitConjugation_eq_self hx]
  exact unitConjugation_inv_apply q x

private theorem unitConjugation_selfAdjoint (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ (q : 𝔸) = q) (x y : 𝔸) :
    involutionTraceForm σ (unitConjugation q x) y =
      involutionTraceForm σ x (unitConjugation q y) := by
  have hqin : σ ((q⁻¹ : 𝔸ˣ) : 𝔸) = (q⁻¹ : 𝔸ˣ) := by
    have hqu : σ.units q = q := Units.ext hq
    change (σ.units q⁻¹ : 𝔸) = _
    rw [σ.units_inv, hqu]
  rw [unitConjugation_apply, involutionTraceForm_mul_right, hqin,
    involutionTraceForm_mul_left, hq, unitConjugation_apply, mul_assoc]

private theorem unitConjugation_dagger (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ.units q = q) (x : 𝔸) :
    unitConjugation q (σ x) = σ (unitConjugation q⁻¹ x) := by
  have hq' := congrArg (fun z : 𝔸ˣ => (z : 𝔸)) hq
  simp only [unitConjugation_apply, inv_inv, σ.apply_mul, mul_assoc]
  rw [show σ (q : 𝔸) = q from hq', ← AlgebraInvolution.units_val σ q⁻¹, σ.units_inv, hq]

end Conjugation

section Contraction

variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The subspace contracted to zero by the inverse powers of conjugation by `q`. -/
def contractionSpace (q : 𝔸ˣ) : Submodule ℝ 𝔸 where
  carrier := {x | Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ x) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Tendsto _ _ _ at hx hy ⊢
    simpa only [map_add, add_zero] using hx.add hy
  smul_mem' r x hx := by
    change Tendsto _ _ _ at hx ⊢
    simpa only [map_smul, smul_zero] using hx.const_smul r

theorem mem_contractionSpace {q : 𝔸ˣ} {x : 𝔸} :
    x ∈ contractionSpace q ↔ Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ x) atTop (𝓝 0) :=
  Iff.rfl

theorem mul_mem_contractionSpace_of_commute {q : 𝔸ˣ} {x z : 𝔸}
    (hx : x ∈ contractionSpace q) (hz : Commute (q : 𝔸) z) : z * x ∈ contractionSpace q := by
  rw [mem_contractionSpace] at hx ⊢
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ z = z :=
    unitConjugation_inv_eq_self (by simpa using hz.pow_left m)
  simpa only [unitConjugation_mul, he, mul_zero] using hx.const_mul z

theorem mem_contractionSpace_mul_of_commute {q : 𝔸ˣ} {x z : 𝔸}
    (hx : x ∈ contractionSpace q) (hz : Commute (q : 𝔸) z) : x * z ∈ contractionSpace q := by
  rw [mem_contractionSpace] at hx ⊢
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ z = z :=
    unitConjugation_inv_eq_self (by simpa using hz.pow_left m)
  simpa only [unitConjugation_mul, he, zero_mul] using hx.mul_const z

variable [FiniteDimensional ℝ 𝔸]

private theorem continuous_involutionTraceForm (σ : AlgebraInvolution ℝ 𝔸) :
    Continuous (fun p : 𝔸 × 𝔸 => involutionTraceForm σ p.1 p.2) := by
  have hσ := σ.linear.continuous_of_finiteDimensional
  have ht := (regularTrace 𝔸).continuous_of_finiteDimensional
  exact (ht.comp ((hσ.comp continuous_fst).mul continuous_snd)).add
    (ht.comp ((hσ.comp continuous_snd).mul continuous_fst))

omit [FiniteDimensional ℝ 𝔸] in
private theorem dagger_units_pow_fixed (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ.units q = q) (m : ℕ) : σ.units (q ^ m) = q ^ m := by
  apply Units.ext
  simp only [AlgebraInvolution.units_val, Units.val_pow_eq_pow_val, involution_apply_pow]
  rw [show σ (q : 𝔸) = q from congrArg (fun z : 𝔸ˣ => (z : 𝔸)) hq]

/-- A contracting vector is orthogonal to any vector commuting with the conjugating unit. -/
theorem involutionTraceForm_eq_zero_of_commute (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ.units q = q) {x z : 𝔸} (hx : x ∈ contractionSpace q)
    (hz : Commute (q : 𝔸) z) : involutionTraceForm σ x z = 0 := by
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ z = z :=
    unitConjugation_inv_eq_self (by simpa using hz.pow_left m)
  have hq' (m : ℕ) : σ (((q ^ m)⁻¹ : 𝔸ˣ) : 𝔸) = ((q ^ m)⁻¹ : 𝔸ˣ) := by
    rw [← AlgebraInvolution.units_val, σ.units_inv, dagger_units_pow_fixed σ hq]
  have hb (m : ℕ) : involutionTraceForm σ (unitConjugation (q ^ m)⁻¹ x) z =
      involutionTraceForm σ x z := by
    rw [unitConjugation_selfAdjoint σ (hq' m), he]
  have ht := ((continuous_involutionTraceForm σ).tendsto (0, z)).comp
    ((mem_contractionSpace.mp hx).prodMk_nhds tendsto_const_nhds)
  have ht' : Tendsto (fun _ : ℕ => involutionTraceForm σ x z) atTop (𝓝 0) := by
    convert ht using 1
    · exact funext fun m => (hb m).symm
    · simp
  exact tendsto_nhds_unique tendsto_const_nhds ht'

/-- The contracting subspace and its dagger image are orthogonal. -/
theorem involutionTraceForm_eq_zero_of_contraction (σ : AlgebraInvolution ℝ 𝔸)
    {q : 𝔸ˣ} (hq : σ.units q = q) {x y : 𝔸} (hx : x ∈ contractionSpace q)
    (hy : y ∈ contractionSpace q) : involutionTraceForm σ x (σ y) = 0 := by
  have hq' (m : ℕ) : σ (((q ^ m)⁻¹ : 𝔸ˣ) : 𝔸) = ((q ^ m)⁻¹ : 𝔸ˣ) := by
    rw [← AlgebraInvolution.units_val, σ.units_inv, dagger_units_pow_fixed σ hq]
  have hb (m : ℕ) : involutionTraceForm σ (unitConjugation (q ^ m)⁻¹ x)
      (σ (unitConjugation (q ^ m)⁻¹ y)) = involutionTraceForm σ x (σ y) := by
    rw [unitConjugation_selfAdjoint σ (hq' m),
      ← unitConjugation_dagger σ (dagger_units_pow_fixed σ hq m), unitConjugation_inv_apply]
  have hσ := σ.linear.continuous_of_finiteDimensional
  have hy' : Tendsto (fun m : ℕ => σ (unitConjugation (q ^ m)⁻¹ y)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (hσ.tendsto 0).comp (mem_contractionSpace.mp hy)
  have ht := ((continuous_involutionTraceForm σ).tendsto (0, 0)).comp
    ((mem_contractionSpace.mp hx).prodMk_nhds hy')
  have ht' : Tendsto (fun _ : ℕ => involutionTraceForm σ x (σ y)) atTop (𝓝 0) := by
    convert ht using 1
    · exact funext fun m => (hb m).symm
    · simp
  exact tendsto_nhds_unique tendsto_const_nhds ht'

end Contraction

section ContractingSubgroup

variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem expUnit_unitConjugation (q : 𝔸ˣ) (x : 𝔸) :
    expUnit 𝔸 (unitConjugation q x) = MulAut.conj q (expUnit 𝔸 x) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact Units.ext (NormedSpace.exp_units_conj q x)

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The subgroup contracted to one by the inverse powers of conjugation by `q`. -/
def contractionSubgroup (L : Subgroup 𝔸ˣ) (q : 𝔸ˣ) : Subgroup 𝔸ˣ where
  carrier := {p | p ∈ L ∧ Tendsto (fun m : ℕ => MulAut.conj (q ^ m)⁻¹ p) atTop (𝓝 1)}
  one_mem' := ⟨L.one_mem, by simp⟩
  mul_mem' {p r} hp hr := by
    change _ ∧ Tendsto _ _ _ at hp hr ⊢
    exact ⟨L.mul_mem hp.1 hr.1, by simpa only [map_mul, mul_one] using hp.2.mul hr.2⟩
  inv_mem' {p} hp := by
    change _ ∧ Tendsto _ _ _ at hp ⊢
    exact ⟨L.inv_mem hp.1, by simpa only [map_inv, inv_one] using hp.2.inv⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem mem_contractionSubgroup {L : Subgroup 𝔸ˣ} {q p : 𝔸ˣ} :
    p ∈ contractionSubgroup L q ↔
      p ∈ L ∧ Tendsto (fun m : ℕ => MulAut.conj (q ^ m)⁻¹ p) atTop (𝓝 1) :=
  Iff.rfl

theorem mem_contractionSubgroup_iff_sub_one {L : Subgroup 𝔸ˣ} {q p : 𝔸ˣ} :
    p ∈ contractionSubgroup L q ↔ p ∈ L ∧ (p : 𝔸) - 1 ∈ contractionSpace q := by
  rw [mem_contractionSubgroup, mem_contractionSpace,
    Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
  change p ∈ L ∧ Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ (p : 𝔸)) atTop (𝓝 1) ↔ _
  apply and_congr_right'
  simp only [map_sub, unitConjugation_one]
  exact ⟨fun h => by simpa only [sub_self] using h.sub_const 1, fun h => by
    simpa only [zero_add, sub_add_cancel] using h.add_const 1⟩

theorem isClosed_contractionSubgroup [FiniteDimensional ℝ 𝔸] {L : Subgroup 𝔸ˣ}
    (hL : IsClosed (L : Set 𝔸ˣ)) (q : 𝔸ˣ) : IsClosed (contractionSubgroup L q : Set 𝔸ˣ) := by
  have he : (contractionSubgroup L q : Set 𝔸ˣ) =
      (L : Set 𝔸ˣ) ∩ (fun p : 𝔸ˣ => (p : 𝔸) - 1) ⁻¹' contractionSpace q :=
    Set.ext fun _ => mem_contractionSubgroup_iff_sub_one
  rw [he]
  exact hL.inter ((contractionSpace q).closed_of_finiteDimensional.preimage
    (Units.continuous_val.sub continuous_const))

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem conj_mem_contractionSubgroup {L : Subgroup 𝔸ˣ} {q p x : 𝔸ˣ}
    (hp : p ∈ L) (hc : Commute q p) (hx : x ∈ contractionSubgroup L q) :
    p * x * p⁻¹ ∈ contractionSubgroup L q := by
  rw [mem_contractionSubgroup] at hx ⊢
  refine ⟨L.mul_mem (L.mul_mem hp hx.1) (L.inv_mem hp), ?_⟩
  have he (m : ℕ) : MulAut.conj (q ^ m)⁻¹ p = p := by
    change (q ^ m)⁻¹ * p * ((q ^ m)⁻¹)⁻¹ = p
    rw [((hc.pow_left m).inv_left).eq, mul_assoc, mul_inv_cancel, mul_one]
  have he' (m : ℕ) : MulAut.conj (q ^ m)⁻¹ (p * x * p⁻¹) =
      p * MulAut.conj (q ^ m)⁻¹ x * p⁻¹ := by
    rw [map_mul, map_mul, map_inv (MulAut.conj (q ^ m)⁻¹), he]
  simpa only [he', mul_one, mul_inv_cancel] using
    (hx.2.const_mul p).mul_const p⁻¹

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem mem_normalizer_contractionSubgroup {L : Subgroup 𝔸ˣ} {q p : 𝔸ˣ}
    (hp : p ∈ L) (hc : Commute q p) :
    p ∈ Subgroup.normalizer (contractionSubgroup L q : Set 𝔸ˣ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨conj_mem_contractionSubgroup hp hc, fun hx => by
    simpa [mul_assoc, ← mul_assoc (p⁻¹) p] using
      conj_mem_contractionSubgroup (L.inv_mem hp) hc.inv_right hx⟩

theorem lieSubmodule_contractionSubgroup [FiniteDimensional ℝ 𝔸] {L : Subgroup 𝔸ˣ}
    (hL : IsClosed (L : Set 𝔸ˣ)) (q : 𝔸ˣ) :
    lieSubmodule (contractionSubgroup L q) (isClosed_contractionSubgroup hL q) =
      lieSubmodule L hL ⊓ contractionSpace q := by
  ext X
  rw [Submodule.mem_inf, mem_lieSubmodule, mem_lieSubmodule]
  constructor
  · intro h
    have hs (t : ℝ) : exp (t • X) - 1 ∈ contractionSpace q :=
      (mem_contractionSubgroup_iff_sub_one.mp (h t)).2
    refine ⟨fun t => (mem_contractionSubgroup.mp (h t)).1, ?_⟩
    have hder : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
    have ht : Tendsto (fun t : ℝ => t⁻¹ • (exp (t • X) - 1)) (𝓝[≠] 0) (𝓝 X) := by
      simpa only [zero_smul, exp_zero, zero_add] using hder.tendsto_slope_zero
    exact (contractionSpace q).closed_of_finiteDimensional.mem_of_tendsto ht
      (Eventually.of_forall fun t => (contractionSpace q).smul_mem _ (hs t))
  · rintro ⟨hL', hX⟩ t
    refine mem_contractionSubgroup.mpr ⟨hL' t, ?_⟩
    have ht := mem_contractionSpace.mp ((contractionSpace q).smul_mem t hX)
    simpa only [expUnit_unitConjugation, Function.comp_def, show expUnit 𝔸 0 = 1 from
      Units.ext (exp_zero)] using ((continuous_expUnit 𝔸).tendsto 0).comp ht

private theorem expUnit_nat_smul (x : 𝔸) (m : ℕ) :
    expUnit 𝔸 ((m : ℝ) • x) = expUnit 𝔸 x ^ m := by
  induction m with
  | zero => exact Units.ext (by simp)
  | succ m ih =>
    apply Units.ext
    rw [Nat.cast_succ, add_smul, one_smul, coe_expUnit, exp_add_of_commute'
      ((Commute.refl x).smul_left (m : ℝ)), pow_succ, Units.val_mul, ← ih]
    rfl

private theorem unitConjugation_expUnit_of_sub_eq_smul {h x : 𝔸} {μ : ℝ}
    (hx : h * x - x * h = μ • x) (t : ℝ) :
    unitConjugation (expUnit 𝔸 (t • h)) x = Real.exp (t * μ) • x := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hmul (y : 𝔸) (r : ℝ) : y * algebraMap ℝ 𝔸 r = r • y :=
    (Algebra.commute_algebraMap_right r y).eq.trans (Algebra.smul_def r y).symm
  have he := sub_eq_iff_eq_add.mp hx
  have hs : SemiconjBy x (t • h + algebraMap ℝ 𝔸 (t * μ)) (t • h) := by
    change x * (t • h + algebraMap ℝ 𝔸 (t * μ)) = (t • h) * x
    rw [mul_add, hmul, mul_smul_comm, smul_mul_assoc, he, smul_add, smul_smul, add_comm]
  have he' := hs.exp_right
  change x * exp (t • h + algebraMap ℝ 𝔸 (t * μ)) = exp (t • h) * x at he'
  rw [exp_add_of_commute' (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.map_exp (algebraMap ℝ 𝔸) (continuous_algebraMap ℝ 𝔸),
    ← Real.exp_eq_exp_ℝ, ← mul_assoc, hmul] at he'
  calc
    unitConjugation (expUnit 𝔸 (t • h)) x =
        (Real.exp (t * μ) • (x * (expUnit 𝔸 (t • h) : 𝔸))) *
          ↑(expUnit 𝔸 (t • h))⁻¹ := by
      rw [unitConjugation_apply, coe_expUnit, ← he']
    _ = _ := by rw [smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- A positive eigenvector of the commutator with `h` contracts under conjugation by
inverse powers of `exp h`. -/
theorem mem_contractionSpace_expUnit_of_sub_eq_smul {h x : 𝔸} {μ : ℝ}
    (hx : h * x - x * h = μ • x) (hμ : 0 < μ) : x ∈ contractionSpace (expUnit 𝔸 h) := by
  have he (m : ℕ) : unitConjugation (expUnit 𝔸 h ^ m)⁻¹ x =
      Real.exp (-(m : ℝ) * μ) • x := by
    have hq : (expUnit 𝔸 h ^ m)⁻¹ = expUnit 𝔸 (-(m : ℝ) • h) := by
      rw [← expUnit_nat_smul, neg_smul]
      exact Units.ext (coe_expUnit_inv _ _)
    rw [hq, unitConjugation_expUnit_of_sub_eq_smul hx]
  rw [mem_contractionSpace]
  simp only [he]
  have ht : Tendsto (fun m : ℕ => -(m : ℝ) * μ) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
      ((tendsto_mul_const_atTop_of_pos hμ).mpr tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, zero_smul] using (Real.tendsto_exp_atBot.comp ht).smul_const x

private theorem unitConjugation_mem_lieSubmodule {L : Subgroup 𝔸ˣ}
    (hL : IsClosed (L : Set 𝔸ˣ)) {p : 𝔸ˣ} (hp : p ∈ Subgroup.normalizer (L : Set 𝔸ˣ))
    {x : 𝔸} (hx : x ∈ lieSubmodule L hL) : unitConjugation p x ∈ lieSubmodule L hL := by
  refine (mem_lieSubmodule hL).mpr fun t => ?_
  rw [← map_smul, expUnit_unitConjugation]
  exact (Subgroup.mem_normalizer_iff.mp hp _).mp ((mem_lieSubmodule hL).mp hx t)

variable [FiniteDimensional ℝ 𝔸]

/-- The local inverse of the exponential on the contracting subgroup extends smoothly to
the ambient algebra near each element of that subgroup. -/
theorem exists_contractionLog_extension {L : Subgroup 𝔸ˣ} (hL : IsClosed (L : Set 𝔸ˣ))
    {q : 𝔸ˣ} (hq : q ∈ L) {p : 𝔸ˣ} (hp : p ∈ contractionSubgroup L q) :
    ∃ (U : Set 𝔸) (f : 𝔸 → 𝔸), IsOpen U ∧ (p : 𝔸) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ r ∈ contractionSubgroup L q, (r : 𝔸) ∈ U →
        f (r : 𝔸) ∈ lieSubmodule (contractionSubgroup L q) (isClosed_contractionSubgroup hL q) ∧
        expUnit 𝔸 (f (r : 𝔸)) = r := by
  let N := contractionSubgroup L q
  let hN := isClosed_contractionSubgroup hL q
  let hE := isExpLieAlgebra_of_isClosed N hN
  have ht := (Units.continuous_val.tendsto (1 : 𝔸ˣ)).comp (mem_contractionSubgroup.mp hp).2
  obtain ⟨m, hm⟩ := (ht.eventually (hE.isOpen_nhdOne.mem_nhds hE.one_mem_nhdOne)).exists
  let C := unitConjugation (q ^ m)⁻¹
  let D := unitConjugation (q ^ m)
  let U := C ⁻¹' hE.nhdOne
  let e := expPartialHomeomorph 𝔸
  let f : 𝔸 → 𝔸 := fun x => D (e.symm (C x))
  have hC : ContDiff ℝ ∞ C := C.toContinuousLinearMap.contDiff
  have hD : ContDiff ℝ ∞ D := D.toContinuousLinearMap.contDiff
  have hnorm := mem_normalizer_contractionSubgroup (L.pow_mem hq m) ((Commute.refl q).pow_right m)
  refine ⟨U, f, hE.isOpen_nhdOne.preimage hC.continuous, hm,
    hD.comp_contDiffOn ((contDiffOn_expPartialHomeomorph_symm 𝔸).comp hC.contDiffOn
      (fun _ hx => hE.nhdOne_subset_target hx)), ?_⟩
  intro r hr hrU
  let r' : N := ⟨MulAut.conj (q ^ m)⁻¹ r,
    (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hnorm) _).mp hr⟩
  have hr' : ((r' : 𝔸ˣ) : 𝔸) ∈ hE.nhdOne := hrU
  refine ⟨unitConjugation_mem_lieSubmodule hN hnorm (hE.symm_mem_lie hr'), ?_⟩
  have he : expUnit 𝔸 (e.symm (C (r : 𝔸))) = (r' : 𝔸ˣ) := Units.ext (hE.exp_symm hr')
  change expUnit 𝔸 (D (e.symm (C (r : 𝔸)))) = r
  rw [expUnit_unitConjugation, he]
  change q ^ m * ((q ^ m)⁻¹ * r * ((q ^ m)⁻¹)⁻¹) * (q ^ m)⁻¹ = r
  simp [mul_assoc, ← mul_assoc (q ^ m) (q ^ m)⁻¹]

/-- The exponential is bijective from the Lie algebra of a contracting subgroup onto
that subgroup. -/
theorem bijOn_expUnit_contractionSubgroup {L : Subgroup 𝔸ˣ} (hL : IsClosed (L : Set 𝔸ˣ))
    {q : 𝔸ˣ} (hq : q ∈ L) :
    Set.BijOn (expUnit 𝔸)
      (lieSubmodule (contractionSubgroup L q) (isClosed_contractionSubgroup hL q) : Set 𝔸)
      (contractionSubgroup L q : Set 𝔸ˣ) := by
  let hN := isClosed_contractionSubgroup hL q
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · change expUnit 𝔸 x ∈ contractionSubgroup L q
    simpa only [one_smul] using (mem_lieSubmodule hN).mp hx 1
  · intro x hx y hy he
    rw [SetLike.mem_coe, lieSubmodule_contractionSubgroup hL] at hx hy
    have ht (z : 𝔸) (hz : z ∈ contractionSpace q) :
        ∀ᶠ m : ℕ in atTop, unitConjugation (q ^ m)⁻¹ z ∈ (expPartialHomeomorph 𝔸).source :=
      (mem_contractionSpace.mp hz).eventually ((expPartialHomeomorph 𝔸).open_source.mem_nhds
        (zero_mem_expPartialHomeomorph_source 𝔸))
    obtain ⟨m, hmx, hmy⟩ := ((ht x hx.2).and (ht y hy.2)).exists
    have he' : expUnit 𝔸 (unitConjugation (q ^ m)⁻¹ x) =
        expUnit 𝔸 (unitConjugation (q ^ m)⁻¹ y) := by
      rw [expUnit_unitConjugation, expUnit_unitConjugation, he]
    have hh := (expPartialHomeomorph 𝔸).injOn hmx hmy
      (congrArg (fun u : 𝔸ˣ => (u : 𝔸)) he')
    simpa only [unitConjugation_apply_inv] using congrArg (unitConjugation (q ^ m)) hh
  · intro p hp
    obtain ⟨U, f, -, hpU, -, hf⟩ := exists_contractionLog_extension hL hq hp
    exact ⟨f (p : 𝔸), hf p hp hpU⟩

end ContractingSubgroup

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The Lie algebra vectors contracted by `exp(-H)` are precisely the specified positive
eigenspace sum. -/
theorem contractionSpace_comap_lieAlgebra {H : R.lieAlgebra} (hH : H ∈ R.pSpace) :
    (contractionSpace (expUnit 𝔸 (H : 𝔸))).comap R.lieAlgebra.toSubmodule.subtype =
      R.iwasawaNilpotentSpace H := by
  let q := expUnit 𝔸 (H : 𝔸)
  let W := contractionSpace q
  let f := R.lieAlgebra.toSubmodule.subtype
  let n := R.iwasawaNilpotentSpace H
  let c := (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace 0
  have hq : R.dagger.units q = q := Units.ext (by
    change R.dagger (NormedSpace.exp (H : 𝔸)) = NormedSpace.exp (H : 𝔸)
    rw [involution_apply_exp, R.mem_pSpace.mp hH])
  have hn : n ≤ W.comap f := by
    refine iSup_le fun μ X hX => ?_
    have he := congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) (Module.End.mem_eigenspace_iff.mp hX)
    exact mem_contractionSpace_expUnit_of_sub_eq_smul he μ.property
  refine le_antisymm ?_ hn
  intro X hX
  have hspan : n ⊔ c ⊔ n.map R.daggerLie = ⊤ := R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top hH
  have hmem : X ∈ n ⊔ c ⊔ n.map R.daggerLie := by rw [hspan]; trivial
  obtain ⟨U, hU, V, ⟨Y, hY, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨P, hP, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hU
  have hY' : (Y : 𝔸) ∈ W := hn hY
  have hP' : (P : 𝔸) ∈ W := hn hP
  have hc : Commute (H : 𝔸) (Z : 𝔸) := by
    have he := congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) (Module.End.mem_eigenspace_iff.mp hZ)
    change (H : 𝔸) * Z - Z * H = (0 : ℝ) • (Z : 𝔸) at he
    exact sub_eq_zero.mp (by simpa only [zero_smul] using he)
  have hzc : Commute (q : 𝔸) (Z : 𝔸) := by
    let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact hc.symm.exp_right.symm
  let T := (Z : 𝔸) + R.dagger (Y : 𝔸)
  have hT : T ∈ W := by
    have hm : (P : 𝔸) + Z + R.dagger (Y : 𝔸) ∈ W := hX
    simpa only [add_assoc, add_sub_cancel_left] using W.sub_mem hm hP'
  have hb : involutionTraceForm R.dagger T T = 0 := by
    change involutionTraceForm R.dagger T ((Z : 𝔸) + R.dagger (Y : 𝔸)) = 0
    rw [map_add, involutionTraceForm_eq_zero_of_commute R.dagger hq hT hzc,
      involutionTraceForm_eq_zero_of_contraction R.dagger hq hT hY', add_zero]
  have hT0 : T = 0 := by
    by_contra ht
    exact (involutionTraceForm_self_pos R.dagger_isPositive ht).ne' hb
  have hz : Z + R.daggerLie Y = 0 := Subtype.ext hT0
  rw [add_assoc, hz, add_zero]
  exact hP

/-- The contracting subgroup in the realization has the specified positive eigenspace sum
as its Lie algebra. -/
theorem lieSubmodule_iwasawa_contraction {H : R.lieAlgebra} (hH : H ∈ R.pSpace) :
    lieSubmodule (contractionSubgroup R.toUnits.range (expUnit 𝔸 (H : 𝔸)))
      (isClosed_contractionSubgroup R.isClosed_range (expUnit 𝔸 (H : 𝔸))) =
      (R.iwasawaNilpotentSpace H).map R.lieAlgebra.toSubmodule.subtype := by
  rw [lieSubmodule_contractionSubgroup R.isClosed_range, ← R.contractionSpace_comap_lieAlgebra hH,
    Submodule.map_comap_eq, Submodule.range_subtype, R.lieAlgebra_toSubmodule, inf_comm]

end RealReductiveGroup

end Langlands.RealReductive
