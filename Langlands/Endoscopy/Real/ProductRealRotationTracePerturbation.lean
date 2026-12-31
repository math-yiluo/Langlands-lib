import Langlands.Endoscopy.Real.ProductRealRotationTraceSquares

/-! # Separating twisted rotations by a rational function of the operator -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology ComplexConjugate

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology Filter
open EvenOrthogonal (Half)

/-- A rotation with the distinguished plane fixed and ordinary multipliers obtained
by dividing each translated eigenvalue by its complex conjugate. -/
def IsRotationPerturbation {m : ℕ} (u : CompactElliptic m) (c : ℝ) (v : CompactElliptic m) : Prop :=
  v none = 1 ∧ ∀ i : Fin m, (v (some i) : ℂ) * (conj (u (some i) : ℂ) + c) =
    (u (some i) : ℂ) + c

variable {m : ℕ} {u : CompactElliptic m}

private theorem exists_perturbation (u : CompactElliptic m) (c : ℝ) :
    ∃ v, IsRotationPerturbation u c v := by
  have aux (w : ℂ) : ∃ z : Circle, (z : ℂ) * conj w = w := by
    by_cases hw : w = 0
    · exact ⟨1, by simp [hw]⟩
    refine ⟨⟨w / conj w,mem_sphere_zero_iff_norm.mpr ?_⟩,div_mul_cancel₀ _ (by simpa)⟩
    rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hw)]
  choose a ha using fun i : Fin m => aux ((u (some i) : ℂ) + c)
  exact ⟨fun i => Option.elim i 1 a,rfl,fun i => by simpa using ha i⟩

private theorem separate {z w : ℂ} (hz : z * conj z = 1) (hw : w * conj w = 1)
    (hz' : z ≠ -1) (hw' : w ≠ -1) (h : z ≠ w) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, (z + c) * (conj w + c) ≠ (w + c) * (conj z + c) := by
  by_cases he : z * conj w = w * conj z
  · have hn : z + conj w - (w + conj z) ≠ 0 := by
      intro hh
      apply h
      have hz0 : conj z + 1 ≠ 0 := by
        intro h0
        exact hz' (by linear_combination z * h0 - hz)
      have hw0 : conj w + 1 ≠ 0 := by
        intro h0
        exact hw' (by linear_combination w * h0 - hw)
      apply mul_right_cancel₀ (mul_ne_zero hz0 hw0)
      linear_combination (conj w + 1) * hz - (conj z + 1) * hw + he + hh
    filter_upwards [self_mem_nhdsWithin] with c hc
    intro hc'
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (show c ≠ 0 from hc)) hn)
      (by linear_combination hc' - he)
  have ho := isOpen_ne_fun (f := fun c : ℝ => (z + c) * (conj w + c))
    (g := fun c : ℝ => (w + c) * (conj z + c)) (by fun_prop) (by fun_prop)
  exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (x := 0) (by simpa using he))

open private eq_or_inv_of_traceCoord from Langlands.Endoscopy.Real.ProductRealRotationTraceSquares

private theorem regular_perturbation (hu : u ∈ simpleCoordinates m) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ v, IsRotationPerturbation u c v →
      Function.Injective (traceCoord ∘ includeCircle m v) := by
  let a := eigenvalues (includeCircle m u)
  change Function.Injective a at hu
  have ha (i : EvenOrthogonal.Index m) : a i * conj (a i) = 1 := by
    rcases i with (_ | i) | (_ | i)
    · simp [a,eigenvalues]
    · exact (Complex.mul_conj _).trans ((congrArg Complex.ofReal (Circle.normSq_coe (u (some i)))).trans Complex.ofReal_one)
    · simp [a,eigenvalues]
    · change ((u (some i))⁻¹ : Circle).val * conj ((u (some i))⁻¹ : Circle).val = 1
      rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  have hs : ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ i j : EvenOrthogonal.Index m,
      i ≠ .inr none → j ≠ .inr none → i ≠ j →
      (a i + c) * (conj (a j) + c) ≠ (a j + c) * (conj (a i) + c) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ≠ .inr none ∧ j ≠ .inr none ∧ i ≠ j
    · filter_upwards [separate (ha i) (ha j) (fun e => h.1 (hu e))
        (fun e => h.2.1 (hu e)) (fun e => h.2.2 (hu e))] with _ h'
      exact fun _ _ _ => h'
    exact Eventually.of_forall fun _ hi hj hij => (h ⟨hi,hj,hij⟩).elim
  filter_upwards [hs] with c hc
  intro v hv
  let b := includeCircle m v
  have hb (i : Half m) : (b i).val * (conj (a (.inl i)) + c) = a (.inl i) + c := by
    cases i with
    | none => change (v none : ℂ) * (conj 1 + c) = 1 + c; simp [hv.1]
    | some i => exact hv.2 i
  have hi : Function.Injective b := by
    intro i j h
    by_contra hn
    apply hc (.inl i) (.inl j) (by simp) (by simp) (mt Sum.inl.inj hn)
    rw [← hb i,← hb j,h,mul_right_comm]
  intro i j h
  rcases eq_or_inv_of_traceCoord h with e | e
  · exact hi e
  change b i = (b j)⁻¹ at e
  cases j with
  | none =>
    have hn : b none = 1 := by change Circle.toUnits (v none) = 1; rw [hv.1,map_one]
    rw [hn,inv_one,← hn] at e
    exact hi e
  | some j =>
    have hj : ((b (some j))⁻¹).val * (conj (a (.inr (some j))) + c) = a (.inr (some j)) + c := by
      change ((v (some j))⁻¹ : Circle).val * (conj ((u (some j))⁻¹ : Circle).val + c) =
        ((u (some j))⁻¹ : Circle).val + c
      rw [Circle.coe_inv_eq_conj,Circle.coe_inv_eq_conj]
      simpa only [map_mul,map_add,Complex.conj_ofReal] using congrArg conj (hv.2 j)
    exfalso
    apply hc (.inl i) (.inr (some j)) (by simp) (by simp) (by simp)
    rw [← hb i,← hj,e,mul_right_comm]

/-- Arbitrarily small nonzero parameters give a rotation with regular ordinary denominator. -/
theorem eventually_regular_rotationPerturbation {s : Shape} (hn : s.NO = 2 * (m + 1))
    (p : Index s ≃ Half m) (hu : u ∈ simpleCoordinates m) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∃ v, IsRotationPerturbation u c v ∧
      denominator (coords (v ∘ p : Torus s)) ≠ 0 := by
  filter_upwards [regular_perturbation hu] with c hc
  obtain ⟨v,hv⟩ := exists_perturbation u c
  refine ⟨v,hv,?_⟩
  unfold denominator
  rw [show s.NO % 2 = 0 by omega]
  exact mul_ne_zero (by simp) (Matrix.det_vandermonde_ne_zero_iff.mpr ((hc v hv).comp p.injective))

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
