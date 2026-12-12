import Langlands.Representation.Archimedean.IsotypicMultiplicitySpace

/-! # Hilbert space evaluation for an isotypic representation -/

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Archimedean

variable {G A E : Type*} [Group G] [Group A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

local notation "P" => multiplicitySpace π K τ
local notation "H" => PiLp 2 (fun _ : Fin d => P)
set_option quotPrecheck false in
local notation "coord" => (fun (x : P) (i : Fin d) => (x.val : PiLp 2 (fun _ : Fin d => E)) i)

/-- Sum the matching coordinates of a tuple of vectors in the multiplicity space. -/
def isotypicEvaluation : H →ₗ[ℂ] E where
  toFun x := ∑ i, coord (x i) i
  map_add' x y := by
    simp only [PiLp.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum]

private theorem isotypicEvaluation_inner
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (x y : H) :
    (d : ℂ) * ⟪isotypicEvaluation π K τ x, isotypicEvaluation π K τ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h (i j : Fin d) :
      (d : ℂ) * ⟪coord (x i) i, coord (y j) j⟫_ℂ =
        if i = j then ⟪x i, y j⟫_ℂ else 0 :=
    natCast_mul_inner_apply hu hτu hτi (x i).2 (y j).2 i j
  change (d : ℂ) * ⟪∑ i, coord (x i) i, ∑ j, coord (y j) j⟫_ℂ = _
  rw [PiLp.inner_apply]
  simp only [sum_inner, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (j : A →* G) (hcomm : ∀ (a : A) (k : K), j a * k = k * j a)

private theorem isotypicEvaluation_product (a : A) (k : K) (x : H) :
    isotypicEvaluation π K τ
      (WithLp.toLp 2 fun i => ∑ l, τ k i l • multiplicityAction π K τ j hcomm a (x l)) =
    π (j a * k) (isotypicEvaluation π K τ x) := by
  change (∑ i, coord (∑ l, τ k i l • multiplicityAction π K τ j hcomm a (x l)) i) =
    π (j a * k) (∑ i, coord (x i) i)
  simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_smul,
    PiLp.smul_apply, multiplicityAction_apply, map_mul, mul_apply_eq_comp, map_sum]
  simp only [(mem_multiplicitySpace_iff _).mp (x _).property, map_sum, map_smul]
  exact Finset.sum_comm

/-- A topologically irreducible representation that is unitary on `K` is a Hilbert sum
of copies of a nonzero `K`-type multiplicity space, with the displayed product action. -/
def IsotypicHilbertEvaluationStatement [CompleteSpace E] : Prop :=
  (∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ) →
  (∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ) →
  (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
  IsTopologicallyIrreducible π →
  (∀ g : G, ∃ (a : A) (k : K), g = j a * k) →
  Nontrivial P →
  ∃ e : H ≃ₗᵢ[ℂ] E, ∀ (a : A) (k : K) (x : H),
    e (WithLp.toLp 2 fun i => ∑ l, τ k i l • multiplicityAction π K τ j hcomm a (x l)) =
      π (j a * k) (e x)

theorem isotypicHilbertEvaluation [CompleteSpace E] :
    IsotypicHilbertEvaluationStatement π K τ j hcomm := by
  intro hu hτu hτi hirr hgen hP
  let c : ℂ := (Real.sqrt (d : ℝ) : ℝ)
  let f : H →ₗ[ℂ] E := c • isotypicEvaluation π K τ
  have hf (x y : H) : ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪c • isotypicEvaluation π K τ x, c • isotypicEvaluation π K τ y⟫_ℂ = _
    have hc : starRingEnd ℂ c * c = (d : ℂ) := by
      simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt
        (Nat.cast_nonneg d), Complex.ofReal_natCast]
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc]
    exact isotypicEvaluation_inner π K τ hu hτu hτi x y
  let F : H →ₗᵢ[ℂ] E :=
    { toLinearMap := f
      norm_map' := fun x => by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (f x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hf] }
  have hF (a : A) (k : K) (x : H) :
      F (WithLp.toLp 2 fun i => ∑ l, τ k i l • multiplicityAction π K τ j hcomm a (x l)) =
        π (j a * k) (F x) := by
    change c • isotypicEvaluation π K τ _ = π (j a * k) (c • isotypicEvaluation π K τ x)
    rw [isotypicEvaluation_product, map_smul]
  let S := F.toLinearMap.range
  have hclosed : IsClosed (S : Set E) := F.isometry.isClosedEmbedding.isClosed_range
  have hstable (g : G) : ∀ v ∈ S, π g v ∈ S := by
    obtain ⟨a, k, rfl⟩ := hgen g
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hF a k x⟩
  have hSurj : Function.Surjective F := by
    rcases hirr.2 S hclosed hstable with hbot | htop
    · obtain ⟨x, hx⟩ := exists_ne (0 : P)
      have hd : 0 < d := by
        by_contra! h
        have hzero := Nat.eq_zero_of_le_zero h
        subst d
        exact hx (Subtype.ext (PiLp.ext fun i => i.elim0))
      let i : Fin d := ⟨0, hd⟩
      let z : H := PiLp.single 2 i x
      have hz : F z = 0 := by
        have hmem : F z ∈ S := ⟨z, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      rw [← F.map_zero] at hz
      have hi := congrArg (fun y : H => y i) (F.injective hz)
      exact (hx (by simpa [z] using hi)).elim
    · exact LinearMap.range_eq_top.mp htop
  exact ⟨LinearIsometryEquiv.ofSurjective F hSurj, hF⟩

end Langlands.Archimedean
