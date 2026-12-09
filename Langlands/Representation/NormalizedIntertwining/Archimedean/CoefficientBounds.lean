import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientContinuity
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs

/-!
# A majorant of the coefficient function at the forward points

The majorant `‖χ_s(m(z))‖`, the bound of the coefficient function by it at the forward points,
and the resulting integrability over `K` times the inversion radical. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local instance unitaryBorelCB {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _
local instance unitaryBorelSpaceCB {n : ℕ} : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance unitaryCompactSpaceCB {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

/-! ### The majorant `‖χ_s(m(z))‖` -/

section Majorant

variable (κ : LeviTensor.CompactFactor F N) (s : Fin B.length → ℂ)

/-- The function `z ↦ ‖χ_s(m(z))‖`, `m(z)` the Levi part of `z` in the smooth Iwasawa
decomposition. -/
def leviMajorant (z : Langlands.GeneralLinear N F) : ℝ :=
  ‖inducingCharacter B s (κ.leviPart B z)‖

theorem continuous_leviMajorant : Continuous (leviMajorant (B := B) κ s) :=
  ((continuous_inducingCharacter B s).comp (κ.continuous_leviPart B)).norm

theorem leviMajorant_of_eq_mul {z : Langlands.GeneralLinear N F} (p : B.parabolic F)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N)
    (hz : z = (p : Langlands.GeneralLinear N F) * k) :
    leviMajorant κ s z = ‖inducingCharacter B s (B.leviProjection F p)‖ := by
  obtain ⟨q, hq, -, hm⟩ := κ.exists_leviCompact_of_eq_mul B p hk hz
  unfold leviMajorant
  rw [hm, inducingCharacter_mul_compact s _ q⁻¹ fun i =>
    ((Subgroup.mem_pi Set.univ).mp (Subgroup.inv_mem _ hq)) i (Set.mem_univ i)]

/-- The majorant is invariant under right translation by `K`. -/
theorem leviMajorant_mul_unitary (z : Langlands.GeneralLinear N F) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) : leviMajorant κ s (z * k) = leviMajorant κ s z := by
  rw [leviMajorant_of_eq_mul κ s (κ.parabolicPart B z) (mul_mem (κ.part_mem z) hk)
    (by rw [← mul_assoc, κ.parabolicPart_mul_part])]
  rfl

/-- The value of the majorant on `ι(m) u k`. -/
theorem leviMajorant_levi_unipotent (m : B.Levi F) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ B.unipotentSubgroup F) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) :
    leviMajorant κ s (B.leviEmbedding F m * u * k) =
      ∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
        ((s i).re + blockHalfExponent B.size i) := by
  obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hu
  rw [leviMajorant_of_eq_mul κ s (B.leviInParabolic F m * v) hk (by
      rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val]
      rfl),
    map_mul, BlockShape.leviProjection_section, (MonoidHom.mem_ker).mp hv, mul_one,
    inducingCharacter_eq_prod, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (blockNorm_pos B m i)]
  simp [blockNorm, normalizedDeterminantAbs_apply]

end Majorant

/-! ### Linearity of tensor-datum functionals -/

section Linear

variable {μK : ∀ i, Measure (unitaryCompact F (B.size i))} [∀ i, IsFiniteMeasure (μK i)]
  {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}

omit [∀ i, IsFiniteMeasure (μK i)] in
theorem TensorDatum.continuous_toFun (D : TensorDatum μK h) : Continuous D.toFun := by
  unfold TensorDatum.toFun
  rw [show (∑ a, (D.term a).coeff • kFiniteProduct π (D.term a).vec) =
      fun m => ∑ a, (D.term a).coeff • kFiniteProduct π (D.term a).vec m from
    funext fun m => by simp [Finset.sum_apply]]
  refine continuous_finsetSum _ fun a _ => ?_
  have hc : Continuous (kFiniteProduct π (D.term a).vec) := continuous_kFiniteProduct _
  exact Continuous.const_smul (M := ℂ) hc (D.term a).coeff

theorem rightShift_sum_smul {G : Type*} [Mul G] {κ : Type*} [Fintype κ] (y : G) (c : κ → ℂ)
    (φ : κ → G → ℂ) : rightShift y (∑ b, c b • φ b) = ∑ b, c b • rightShift y (φ b) := by
  funext m
  simp [rightShift, Finset.sum_apply]

theorem TensorDatum.eval_sum_smul (D : TensorDatum μK h) {κ : Type} [Fintype κ] (c : κ → ℂ)
    (φ : κ → B.Levi F → ℂ) (hφ : ∀ b, Continuous (φ b)) :
    D.eval (∑ b, c b • φ b) = ∑ b, c b * D.eval (φ b) := by
  have key : ∀ a, leviOrbitFunctional μK (D.term a).data (∑ b, c b • φ b) =
      ∑ b, c b * leviOrbitFunctional μK (D.term a).data (φ b) := fun a => by
    rw [leviOrbitFunctional_sum μK _ Finset.univ (fun b => c b • φ b)
      fun b _ => (hφ b).const_smul (c b)]
    exact Finset.sum_congr rfl fun b _ => leviOrbitFunctional_smul μK _ (c b) (φ b)
  simp only [TensorDatum.eval, key, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end Linear

/-! ### The bound -/

section Bound

variable (κ : LeviTensor.CompactFactor F N) (σ : Equiv.Perm (Fin B.length))
  {μK : ∀ i, Measure (unitaryCompact F (B.size i))} [∀ i, IsFiniteMeasure (μK i)]
  [∀ i, SigmaFinite (μK i)]
  {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}
  (s : Fin B.length → ℂ) (s' : Fin (permutedShape B σ).length → ℂ)

/-- **A majorant of the coefficient function.** If `w z = u k'` with `u` in the unipotent radical
of `σB` and `k' ∈ K`, then `‖Ψ(z)‖ ≤ C ‖χ_s(m(z))‖` with `C` independent of `z`. -/
theorem exists_norm_coefficientFunction_le
    (hiii : ∀ i (u v : (π i).KFinite)
      (θu : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, ‖orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x))‖ ≤
        Real.sqrt ((h i).inner u u).re * Real.sqrt ((h i).inner v v).re)
    {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (E : ι → TensorDatum μK h)
    {ι' : Type} [Fintype ι'] (x' : ι' → Langlands.GeneralLinear N F)
    (E' : ι' → TensorDatum μK h) {f g : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f)
    (hg : Continuous g)
    (hgU : ∀ u ∈ (permutedShape B σ).unipotentSubgroup F, ∀ z, g (u * z) = g z)
    (hexp' : ∀ k : unitaryCompact F N, leviPullback σ (slice (permutedShape B σ) s' g k) =
      ∑ b, g (x' b * k) • (E' b).toFun) :
    ∃ C, ∀ (z : Langlands.GeneralLinear N F) (k' : unitaryCompact F N)
      (u : Langlands.GeneralLinear N F), u ∈ (permutedShape B σ).unipotentSubgroup F →
      weylRepresentative F B σ * z = u * k' →
        ‖coefficientFunction κ σ s s' x E f g z‖ ≤ C * leviMajorant κ s z := by
  have hbf : ∀ a, ∃ C, ∀ k : unitaryCompact F N, ‖f (x a * (k : Langlands.GeneralLinear N F))‖ ≤ C :=
    fun a => exists_bound_of_continuous_compact (hf.comp (continuous_const.mul continuous_subtype_val))
  have hbg : ∀ b, ∃ C, ∀ k : unitaryCompact F N, ‖g (x' b * (k : Langlands.GeneralLinear N F))‖ ≤ C :=
    fun b => exists_bound_of_continuous_compact (hg.comp (continuous_const.mul continuous_subtype_val))
  choose Cf hCf using hbf
  choose Cg hCg using hbg
  refine ⟨∑ a, ∑ b, |Cf a| * (|Cg b| * (E a).bound (E' b)), fun z k' u hu hz => ?_⟩
  have hgz : gValue σ s' g z = ∑ b, g (x' b * k') • (E' b).toFun := by
    unfold gValue
    rw [hz, slice_unipotent_mul s' hgU hu, hexp']
  have hcont : ∀ b, Continuous (rightShift (κ.leviPart B z)⁻¹ (E' b).toFun) := fun b =>
    (E' b).continuous_toFun.comp (continuous_id.mul continuous_const)
  have key : ∀ a, ‖f (x a * κ.part z) * starRingEnd ℂ ((E a).eval
      (rightShift (κ.leviPart B z)⁻¹ (gValue σ s' g z)))‖ ≤
      ∑ b, |Cf a| * (|Cg b| * (E a).bound (E' b)) := by
    intro a
    rw [hgz, rightShift_sum_smul, TensorDatum.eval_sum_smul _ _ _ hcont, norm_mul,
      Complex.norm_conj, ← Finset.mul_sum]
    refine mul_le_mul ((hCf a ⟨_, κ.part_mem z⟩).trans (le_abs_self _)) ?_ (norm_nonneg _)
      (abs_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul ((hCg b k').trans (le_abs_self _))
      (TensorDatum.norm_eval_rightShift_le hiii (E a) (E' b) _) (norm_nonneg _) (abs_nonneg _)
  unfold coefficientFunction leviMajorant
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => key a))
    (norm_nonneg _)

variable [MeasurableSpace F] [BorelSpace F]

/-- **Integrability at the forward points** from the majorant. -/
theorem integrable_forward_of_le (μF : Langlands.HarmonicAnalysis.AdditiveHaarMeasure F)
    (μ : Measure (unitaryCompact F N)) [IsFiniteMeasure μ] {Ψ : Langlands.GeneralLinear N F → ℂ}
    (hΨ : Continuous Ψ) {C : ℝ}
    (hC : ∀ (z : Langlands.GeneralLinear N F) (k' : unitaryCompact F N)
      (u : Langlands.GeneralLinear N F), u ∈ (permutedShape B σ).unipotentSubgroup F →
      weylRepresentative F B σ * z = u * k' → ‖Ψ z‖ ≤ C * leviMajorant κ s z)
    (hmaj : Integrable (fun x => leviMajorant κ s ((weylRepresentative F B σ)⁻¹ *
      inversionRadical F B σ x * 1)) (Measure.pi fun _ => μF.measure)) :
    Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
        Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 *
          weylRepresentative F B σ * p.1.val))
      (μ.prod (Measure.pi fun _ => μF.measure)) := by
  have hpt : Continuous fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
      (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 * weylRepresentative F B σ *
        p.1.val :=
    ((continuous_const.mul ((continuous_inversionRadical B σ).comp continuous_snd)).mul
      continuous_const).mul (continuous_subtype_val.comp continuous_fst)
  refine Integrable.mono' ((hmaj.const_mul C).comp_snd μ) (hΨ.comp hpt).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hwk : weylRepresentative F B σ * p.1.val ∈ unitaryCompact F N :=
    mul_mem (weylRepresentative_mem_unitaryCompact B σ) p.1.2
  have h1 := hC ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 *
    weylRepresentative F B σ * p.1.val) ⟨_, hwk⟩ _ (inversionRadical_mem B σ p.2)
    (by show _ = _ * (weylRepresentative F B σ * p.1.val); group)
  have h2 := leviMajorant_mul_unitary κ s ((weylRepresentative F B σ)⁻¹ *
    inversionRadical F B σ p.2 * 1) hwk
  rw [show (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 * 1 *
      (weylRepresentative F B σ * p.1.val) = (weylRepresentative F B σ)⁻¹ *
        inversionRadical F B σ p.2 * weylRepresentative F B σ * p.1.val by group] at h2
  rw [h2] at h1
  exact h1

end Bound

end Langlands.NormalizedIntertwining.Archimedean
