import Langlands.Stabilization.Ordinary.Spectral.MatrixInsertion

/-! Realization of scalar multiples of alternating traces by single tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Function
open scoped ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral

open MatrixInsertion

variable {X T : Type*} [AddCommGroup T] [Module ℂ T]

/-- A family of matrix actions of a common test space, closed under products.
No identity test is required. -/
structure MatrixTests (X T : Type*) [AddCommGroup T] [Module ℂ T] where
  size : X → ℕ
  op : ∀ x, T →ₗ[ℂ] Mat (size x)
  product : ∀ f g, ∃ h, ∀ x, op x h = op x f * op x g

namespace MatrixTests

variable (D : MatrixTests X T) {N : ℕ}

def tr (x : X) : T →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin (D.size x)) ℂ ℂ).comp (D.op x)

def alt (l f r : Index N → T) (x : X) : ℂ :=
  alternating (D.op x ∘ l) (D.op x ∘ r) (D.op x ∘ f)

private theorem list_prod (s : List T) (hs : s ≠ []) :
    ∃ g, ∀ x, D.op x g = (s.map (D.op x)).prod := by
  induction s with
  | nil => contradiction
  | cons f s ih =>
    by_cases he : s = []
    · exact ⟨f, fun x => by simp [he]⟩
    obtain ⟨g,hg⟩ := ih he
    obtain ⟨h,hh⟩ := D.product f g
    exact ⟨h, fun x => by rw [hh, hg, List.map_cons, List.prod_cons]⟩

theorem realize (hn : 0 < N) (l f r : Index N → T) :
    ∃ g, ∀ x, D.tr x g = D.alt l f r x := by
  have hw (σ : Equiv.Perm (Index N)) :
      ∃ g, ∀ x, D.tr x g = Matrix.trace (List.ofFn (fun i =>
        D.op x (l i) * D.op x (f (σ i)) * D.op x (r i))).prod := by
    choose p hp using fun i => D.product (l i) (f (σ i))
    choose q hq using fun i => D.product (p i) (r i)
    have hs : List.ofFn q ≠ [] := by
      intro he
      have h := congrArg List.length he
      exact (Nat.mul_pos hn hn).ne' (by simpa using h)
    obtain ⟨g,hg⟩ := D.list_prod _ hs
    refine ⟨g, fun x => ?_⟩
    change Matrix.trace (D.op x g) = _
    rw [hg, List.map_ofFn]
    simp only [comp_def, hq, hp]
  choose g hg using hw
  refine ⟨∑ σ : Equiv.Perm (Index N), (Equiv.Perm.sign σ : ℤ) • g σ, fun x => ?_⟩
  rw [map_sum, alt, alternating_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, hg σ x]
  rfl

theorem vanishes_at (l f r : Index N → T) (x : X) (hx : D.size x < N) :
    D.alt l f r x = 0 := by
  rw [alt, MatrixInsertion.vanishes hx (alternating (D.op x ∘ l) (D.op x ∘ r))]
  rfl

theorem detects_at (x : X) (hn : 0 < N) (hx : D.size x = N)
    (full : Surjective (D.op x)) :
    ∃ l f r : Index N → T, D.alt l f r x = 1 := by
  subst N
  obtain ⟨l,f,r,he⟩ := MatrixInsertion.detects hn
  let j := surjInv full
  have hj (a : Index (D.size x) → Mat (D.size x)) : D.op x ∘ (j ∘ a) = a :=
    funext fun i => surjInv_eq full _
  exact ⟨j ∘ l, j ∘ f, j ∘ r, by rw [alt, hj, hj, hj, he]⟩

/-- Functions whose products with every alternating trace are ordinary
test traces on the range of sizes at most `N`. -/
def factors (N : ℕ) : Submodule ℂ (X → ℂ) where
  carrier := {p | ∀ l f r : Index N → T, ∃ g, ∀ x, D.size x ≤ N →
    D.tr x g = p x * D.alt l f r x}
  zero_mem' := fun _ _ _ => ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    intro a b ha hb l f r
    obtain ⟨g,hg⟩ := ha l f r
    obtain ⟨k,hk⟩ := hb l f r
    exact ⟨g + k, fun x hx => by rw [map_add, hg x hx, hk x hx, Pi.add_apply, add_mul]⟩
  smul_mem' := by
    intro c a ha l f r
    obtain ⟨g,hg⟩ := ha l f r
    exact ⟨c • g, fun x hx => by rw [map_smul, hg x hx, Pi.smul_apply, smul_mul_assoc]⟩

theorem one_mem (hn : 0 < N) : (1 : X → ℂ) ∈ D.factors N := by
  intro l f r
  obtain ⟨g,hg⟩ := D.realize hn l f r
  exact ⟨g, fun x _ => by rw [hg, Pi.one_apply, one_mul]⟩

theorem mul_trace_mem (hn : 0 < N) (g : T) {p : X → ℂ} (hp : p ∈ D.factors N) :
    (fun x => D.tr x g * p x) ∈ D.factors N := by
  intro l f r
  choose k hk using fun i => D.product g (f i)
  choose t ht using fun i => hp l (update f i (k i)) r
  refine ⟨(N : ℂ)⁻¹ • ∑ i, t i, fun x hx => ?_⟩
  have hu (i) : D.op x ∘ update f i (k i) =
      update (D.op x ∘ f) i (D.op x g * (D.op x ∘ f) i) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [hk]
    · simp [he]
  rw [map_smul, map_sum, smul_eq_mul]
  simp_rw [fun i => ht i x hx, alt, hu]
  rw [← Finset.mul_sum, trace_mul hx]
  change (N : ℂ)⁻¹ * (p x * ((N : ℂ) * D.tr x g * D.alt l f r x)) = _
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← div_eq_inv_mul, div_eq_iff hN, alt]
  ring

theorem zero_iff (x : X) (full : Surjective (D.op x)) (f : T) :
    D.op x f = 0 ↔ ∀ g, Matrix.trace (D.op x g * D.op x f) = 0 := by
  constructor
  · intro he g
    rw [he, mul_zero, Matrix.trace_zero]
  · intro h
    ext i j
    obtain ⟨g,hg⟩ := full (Matrix.single j i 1)
    simpa only [hg, Matrix.trace_single_mul, one_smul, Matrix.zero_apply] using h g

theorem ker_eq (x y : X) (hx : Surjective (D.op x)) (hy : Surjective (D.op y))
    (he : ∀ f, D.tr x f = D.tr y f) :
    LinearMap.ker (D.op x) = LinearMap.ker (D.op y) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, D.zero_iff x hx, D.zero_iff y hy]
  refine forall_congr' fun g => ?_
  obtain ⟨k,hk⟩ := D.product g f
  rw [← hk x, ← hk y]
  exact iff_of_eq (congrArg (· = 0) (he k))

def SelfAdjointTraces : Prop :=
  ∀ f : T, ∃ g : T, ∀ x, D.tr x g = conj (D.tr x f)

theorem real_trace (hs : D.SelfAdjointTraces) (f : T) :
    ∃ g, ∀ x, D.tr x g = ((D.tr x f).re : ℂ) := by
  obtain ⟨g,hg⟩ := hs f
  refine ⟨(2 : ℂ)⁻¹ • (f + g), fun x => ?_⟩
  rw [map_smul, map_add, hg, Complex.re_eq_add_conj, smul_eq_mul, div_eq_inv_mul]

theorem real_separates (hs : D.SelfAdjointTraces) (x y : X)
    (hx : Surjective (D.op x)) (hy : Surjective (D.op y))
    (hne : LinearMap.ker (D.op x) ≠ LinearMap.ker (D.op y)) :
    ∃ f : T, (D.tr x f).re ≠ (D.tr y f).re ∧
      ∃ g, ∀ z, D.tr z g = ((D.tr z f).re : ℂ) := by
  by_contra hn
  have he (f : T) : (D.tr x f).re = (D.tr y f).re :=
    Classical.byContradiction fun h => hn ⟨f, h, D.real_trace hs f⟩
  apply hne
  apply D.ker_eq x y hx hy
  intro f
  apply Complex.ext (he f)
  simpa [Complex.mul_re] using he (Complex.I • f)

end MatrixTests
end Langlands.Stabilization.Ordinary.Spectral
