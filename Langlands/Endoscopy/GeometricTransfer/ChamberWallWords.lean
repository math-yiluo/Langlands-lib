import Langlands.Endoscopy.GeometricTransfer.ChamberJumps

/-! # Derivative word comparisons at a simple wall -/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber.EllipticFamily
universe u v w
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  (B : EllipticFamily charts) (x : A.Q)

/-- Finite expressions in ordinary directional derivatives on the other
charts. Coefficients may have a pole of finite order at zero. -/
inductive Word : (ℝ → ℂ) → Prop
  | zero : Word (fun _ => 0)
  | derivative (d : D) (hd : B.Outside d) (n : ℕ) (u : Fin n → (charts d).E)
      (y : ℝ → (charts d).E) (hy : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖y t‖ ≤ t) :
      Word (fun t => iteratedFDeriv ℝ n ((charts d).extend x) (y t) u)
  | add {f g : ℝ → ℂ} (hf : Word f) (hg : Word g) : Word (fun t => f t + g t)
  | mul (a : ℝ → ℂ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
      (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ k * ‖a t‖ ≤ C) {f : ℝ → ℂ} (hf : Word f) :
      Word (fun t => a t * f t)
  | congr {f g : ℝ → ℂ} (hf : Word f) (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) : Word g

/-- Control by finitely many orders of derivatives in the outside charts. -/
def Estimate {F : Type*} [Norm F] (f : ℝ → F) : Prop :=
  ∃ (N k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : ℝ, 0 ≤ b →
    B.Bound x N t b → t ^ k * ‖f t‖ ≤ C * b

variable {B x}

theorem Word.const_mul (a : ℂ) {f : ℝ → ℂ} (h : B.Word x f) :
    B.Word x (fun t => a * f t) :=
  Word.mul (B := B) (x := x) (fun _ => a) 0 ‖a‖ (norm_nonneg a)
    (Eventually.of_forall fun _ => by simp) h

theorem Bound.mono {t b : ℝ} {N M : ℕ} (h : B.Bound x M t b) (hn : N ≤ M) :
    B.Bound x N t b := fun d hd j hj => h d hd j (hj.trans hn)

theorem Word.estimate {f : ℝ → ℂ} (h : B.Word x f) : B.Estimate x f := by
  induction h with
  | zero => exact ⟨0, 0, 0, le_rfl, Eventually.of_forall fun _ _ _ _ => by simp⟩
  | derivative d hd n u y hy =>
    refine ⟨n, 0, ∏ i, ‖u i‖, by positivity, ?_⟩
    filter_upwards [hy] with t ht b hb h
    rw [pow_zero, one_mul, mul_comm _ b]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h d hd n le_rfl _ ht) (by positivity))
  | @add f g _ _ ih jh =>
    obtain ⟨N, k, C, hC, hc⟩ := ih
    obtain ⟨M, l, E, hE, he⟩ := jh
    refine ⟨N + M, k + l, C + E, add_nonneg hC hE, ?_⟩
    filter_upwards [hc, he, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht hu hp h₁ b hb h
    change 0 < t at hp
    rw [add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ t ^ (k+l))).trans ?_
    rw [mul_add]
    refine add_le_add (le_trans ?_ (ht b hb (h.mono (Nat.le_add_right N M))))
      (le_trans ?_ (hu b hb (h.mono (Nat.le_add_left M N))))
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h₁.le
        (Nat.le_add_right k l)) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h₁.le
        (Nat.le_add_left l k)) (norm_nonneg _)
  | @mul a k C hC ha f _ ih =>
    obtain ⟨N, l, E, hE, he⟩ := ih
    refine ⟨N, k + l, C * E, mul_nonneg hC hE, ?_⟩
    filter_upwards [ha, he, self_mem_nhdsWithin] with t ht hu hp b hb h
    change 0 < t at hp
    rw [norm_mul, pow_add, mul_mul_mul_comm, mul_assoc C]
    exact mul_le_mul ht (hu b hb h) (by positivity) hC
  | congr _ he ih =>
    obtain ⟨N, k, C, hC, hc⟩ := ih
    refine ⟨N, k, C, hC, ?_⟩
    filter_upwards [he, hc] with t ht hu
    rwa [← ht]

private theorem of_coordinates {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Type} [Fintype I] (T : F →ₗ[ℝ] I → ℂ) (hT : Function.Injective T)
    (f : ℝ → F) (hf : ∀ i, B.Estimate x (fun t => T (f t) i)) : B.Estimate x f := by
  classical
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let R := S.toContinuousLinearMap
  have hs (w : F) : R (T w) = w := DFunLike.congr_fun hS w
  unfold Estimate at hf
  choose N k C hC hc using hf
  let M := Finset.univ.sup N
  let l := Finset.univ.sup k
  let E := ∑ i, C i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => hC i
  refine ⟨M, l, ‖R‖ * E, mul_nonneg (norm_nonneg _) hE, ?_⟩
  filter_upwards [eventually_all.mpr hc, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t htc hp h₁ b hb h
  change 0 < t at hp
  have ht : ‖t ^ l • T (f t)‖ ≤ E * b := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hE hb)).mpr
    intro i
    have hi := htc i b hb (h.mono (Finset.le_sup (f := N) (Finset.mem_univ i)))
    have hci : C i ≤ E := Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ l)]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h₁.le
      (Finset.le_sup (f := k) (Finset.mem_univ i))) (norm_nonneg _))
      (hi.trans (mul_le_mul_of_nonneg_right hci hb))
  have hh := (R.le_opNorm (t ^ l • T (f t))).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rwa [map_smul, hs, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ l), ← mul_assoc] at hh

theorem estimate_multilinear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (f : ℝ → V [×n]→L[ℝ] ℂ)
    (h : ∀ u, B.Word x (fun t => f t u)) : B.Estimate x f := by
  let I := Fin (Module.finrank ℝ V)
  let e := Module.finBasis ℝ V
  let T : (V [×n]→L[ℝ] ℂ) →ₗ[ℝ] (Fin n → I) → ℂ :=
    { toFun := fun F j => F (fun i => e (j i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    intro F G he
    have : F.toMultilinearMap = G.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => e) fun j => congrFun he j
    ext u
    exact DFunLike.congr_fun this u
  exact of_coordinates T hT f fun j => (h _).estimate

variable (B) {i : B.I} (S : (B.piece i).Sectors)

/-- Directional versions of the wall differences suffice. No uniformity in
the words, in the test, or in the derivative order is required. -/
theorem jump_of_words [FiniteDimensional ℝ (B.piece i).base.E]
    (h : ∀ c d, S.walls.Meet c d →
      ∃ v ∈ S.walls.simple, v ∈ closure (S.walls.sector c) ∧ v ∈ closure (S.walls.sector d) ∧
        ∀ (x : A.Q) (n : ℕ) (u : Fin n → (B.piece i).base.E), B.Word x (fun t =>
          iteratedFDeriv ℝ n (S.extend c x) (t • v) u -
          iteratedFDeriv ℝ n (S.extend d x) (t • v) u)) : B.Jump S := by
  intro c d hcd
  obtain ⟨v, hv, hc, hd, he⟩ := h c d hcd
  refine ⟨v, hv, hc, hd, fun x n => ?_⟩
  exact estimate_multilinear (B := B) (x := x) (fun t =>
    iteratedFDeriv ℝ n (S.extend c x) (t • v) - iteratedFDeriv ℝ n (S.extend d x) (t • v)) (he x n)

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber.EllipticFamily
