import Langlands.BaseChange.Unitary.PrincipalSeriesTwistedExpansion
import Langlands.Representation.Character.ShiftedCharacterInterpolationProof

/-! # Simultaneous interpolation on ordinary and twisted elementary tests -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.HarmonicAnalysis

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {B : BorelData G} {B₀ : BorelData H} {σ : CyclicBorelAction B}
  {T : TorusCoordinates B} {R : RootData T} {T₀ : TorusCoordinates B₀} {R₀ : RootData T₀}

private theorem regular_mul {x y : B.borel.M} (hx : IsRegularTorusPoint R x)
    (hy : IsRegularTorusPoint R y) : IsRegularTorusPoint R (x * y) := by
  intro i
  rw [map_mul, toAdd_mul, map_add]
  exact add_pos (hx i) (hy i)

private theorem regular_pow_mul {z : B.borel.M} (hz : IsRegularTorusPoint R z) (x : B.borel.M) :
    ∃ m : ℕ, ∀ k ≥ m, IsRegularTorusPoint R (z ^ k * x) := by
  let r (i : Fin R.count) := (-(R.root i (T.valuation x).toAdd)).toNat + 1
  refine ⟨Finset.univ.sup r, fun k hk i => ?_⟩
  have he : r i ≤ k := (Finset.le_sup (f := r) (Finset.mem_univ i)).trans hk
  rw [map_mul, map_pow, toAdd_mul, toAdd_pow, map_add,
    map_nsmul, nsmul_eq_mul]
  have hb : (k : ℤ) ≤ k * R.root i (T.valuation z).toAdd := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ R.root i (T.valuation z).toAdd from hz i)
      (Int.natCast_nonneg k)
  unfold r at he
  omega

private theorem regular_pow {z : B.borel.M} (hz : IsRegularTorusPoint R z) {k : ℕ}
    (hk : 0 < k) : IsRegularTorusPoint R (z ^ k) := by
  intro i
  rw [map_pow, toAdd_pow, map_nsmul, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast hk) (hz i)

namespace CyclicBorelAction.NormComparison

variable (N : σ.NormComparison B₀)

/-- The submonoid of elements regular on both sides, with the identity adjoined. -/
def regularMonoid (R : RootData T) (R₀ : RootData T₀) : Submonoid B.borel.M where
  carrier := {t | t = 1 ∨ IsRegularTorusPoint R t ∧ IsRegularTorusPoint R₀ (N.norm t)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | ⟨ha, ha'⟩) hb
    · rwa [one_mul]
    rcases hb with rfl | ⟨hb, hb'⟩
    · rw [mul_one]; exact Or.inr ⟨ha, ha'⟩
    exact Or.inr ⟨regular_mul ha hb, by rw [map_mul]; exact regular_mul ha' hb'⟩

variable {N} {z : B.borel.M}

theorem regularMonoid_shift (hz : IsRegularTorusPoint R z)
    (hn : IsRegularTorusPoint R₀ (N.norm z)) (x : B.borel.M) :
    ∃ y ∈ N.regularMonoid R R₀, y * x ∈ N.regularMonoid R R₀ := by
  obtain ⟨m, hm⟩ := regular_pow_mul hz x
  obtain ⟨l, hl⟩ := regular_pow_mul hn (N.norm x)
  let k := m + l + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨z ^ k, Or.inr ⟨regular_pow hz hk, ?_⟩, Or.inr ⟨hm k (by unfold k; omega), ?_⟩⟩
  · rw [map_pow]; exact regular_pow hn hk
  · rw [map_mul, map_pow]; exact hl k (by unfold k; omega)

/-- A common functional removes the elementary factor and assigns each torus character
its chosen value. Its output only depends on the doubly regular locus. -/
theorem exists_regularFunctional (hz : IsRegularTorusPoint R z)
    (hn : IsRegularTorusPoint R₀ (N.norm z)) (φ : (B.borel.M →* ℂˣ) → ℂ) :
    ∃ L : (B.borel.M → ℂ) →ₗ[ℂ] ℂ,
      (∀ f g, (∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) → f t = g t) →
        L f = L g) ∧
      ∀ η : B.borel.M →* ℂˣ, L (fun t => elementaryFactor R₀ (N.norm t) * (η t : ℂ)) = φ η := by
  let C := N.regularMonoid R R₀
  obtain ⟨l, hl⟩ := Character.shiftedCharacterInterpolation _ ℂ C (regularMonoid_shift hz hn) z φ
  let E : (B.borel.M → ℂ) →ₗ[ℂ] (C → ℂ) :=
    { toFun := fun f t => f (z * t.val) / elementaryFactor R₀ (N.norm (z * t.val))
      map_add' := fun f g => funext fun t => add_div _ _ _
      map_smul' := fun c f => funext fun t => mul_div_assoc _ _ _ }
  refine ⟨l.comp E, ?_, ?_⟩
  · intro f g h
    apply congrArg l
    funext t
    have he : IsRegularTorusPoint R (z * t.val) ∧ IsRegularTorusPoint R₀ (N.norm (z * t.val)) := by
      rcases t.property with h | ⟨h, h'⟩
      · rw [h, mul_one]; exact ⟨hz, hn⟩
      exact ⟨regular_mul hz h, by rw [map_mul]; exact regular_mul hn h'⟩
    exact congrArg (· / elementaryFactor R₀ (N.norm (z * t.val))) (h _ he.1 he.2)
  intro η
  refine Eq.trans (congrArg l (funext fun t => ?_)) (hl η)
  have hq : (0 : ℝ) < T₀.q := by exact_mod_cast (Nat.zero_lt_of_lt T₀.one_lt_q)
  have he : elementaryFactor R₀ (N.norm (z * t.val)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
  exact mul_div_cancel_left₀ _ he

variable [T2Space G] [T2Space H]

/-- Read the regular tests of a distribution as a function on its torus, extended
by zero where no elementary support is given by the datum. -/
noncomputable def testValues {X : Type*} [Group X] [TopologicalSpace X] [T2Space X]
    (P : BorelData X) (θ : MulAut X) (d : SchwartzBruhat X → ℂ) (t : P.borel.M) : ℂ := by
  classical
  exact if h : IsElementarySupport P θ t then d (elementaryTest P h) else 0

omit [T2Space G] [T2Space H] in
private theorem apply_expansion {ι : Type*} (S : Finset ι) (b : ι → ℂ)
    (ψ : ι → B.borel.M →* ℂˣ) (f : B.borel.M → ℂ)
    (h : ∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      f t = elementaryFactor R₀ (N.norm t) * ∑ i ∈ S, b i * (ψ i t : ℂ))
    (L : (B.borel.M → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ f g : B.borel.M → ℂ,
      (∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) → f t = g t) → L f = L g)
    {φ : (B.borel.M →* ℂˣ) → ℂ}
    (hp : ∀ η : B.borel.M →* ℂˣ, L (fun t => elementaryFactor R₀ (N.norm t) * (η t : ℂ)) = φ η) :
    L f = ∑ i ∈ S, b i * φ (ψ i) := by
  let g (i : ι) (t : B.borel.M) := elementaryFactor R₀ (N.norm t) * (ψ i t : ℂ)
  refine (hl f (∑ i ∈ S, b i • g i) ?_).trans ?_
  · intro t ht hn
    rw [h t ht hn, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, mul_left_comm (elementaryFactor _ _)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, show L (g i) = _ from hp (ψ i)]

/-- One linear functional extracts the prescribed spherical values on both sides. -/
theorem exists_traceInterpolation (hz : IsRegularTorusPoint R z)
    (hn : IsRegularTorusPoint R₀ (N.norm z)) (a : (B.borel.M →* ℂˣ) → ℂ) :
    ∃ L : (B.borel.M → ℂ) →ₗ[ℂ] ℂ,
      (∀ f g : B.borel.M → ℂ,
        (∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) → f t = g t) → L f = L g) ∧
      (∀ d y, N.OrdinaryExpansion R₀ a d y → L (fun t => testValues B₀ 1 d (N.norm t)) = y) ∧
      (∀ d y, N.TwistedExpansion R R₀ a d y → L (testValues B σ.automorphism d) = y) := by
  obtain ⟨L, hl, hp⟩ := exists_regularFunctional hz hn (N.sphericalCoefficient R₀ a)
  refine ⟨L, hl, ?_, ?_⟩
  · rintro d y ⟨χ, S, h, he⟩
    refine (apply_expansion S (fun _ => 1) (fun w => (χ.weylCharacter w).comp N.norm)
      (fun t => testValues B₀ 1 d (N.norm t)) ?_ L hl hp).trans ?_
    · intro t _ ht
      obtain ⟨hs, hd⟩ := h _ ht
      rw [testValues, dite_eq_left hs, hd]
      simp only [MonoidHom.comp_apply, one_mul]
    simpa only [one_mul] using he
  rintro d y ⟨χ, S, b, h, he⟩
  refine (apply_expansion (N.fixedJacquetCharacters χ S) b id (testValues B σ.automorphism d)
    ?_ L hl hp).trans he
  intro t ht hn'
  obtain ⟨hs, hd⟩ := h t ht hn'
  rw [testValues, dite_eq_left hs]
  exact hd

/-- Compare arbitrary finite linear combinations. Terms for which both the regular
and spherical traces vanish need no character expansion. -/
theorem replace_regular_traces (hz : IsRegularTorusPoint R z)
    (hn : IsRegularTorusPoint R₀ (N.norm z)) (a : (B.borel.M →* ℂˣ) → ℂ)
    {I J : Type*} [Fintype I] [Fintype J] (c : I → ℂ) (b : J → ℂ)
    (d : I → SchwartzBruhat H → ℂ) (e : J → SchwartzBruhat G → ℂ)
    (x : I → ℂ) (y : J → ℂ)
    (hx : ∀ i, N.OrdinaryExpansion R₀ a (d i) (x i) ∨
      (x i = 0 ∧ ∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
        testValues B₀ 1 (d i) (N.norm t) = 0))
    (hy : ∀ j, N.TwistedExpansion R R₀ a (e j) (y j) ∨
      (y j = 0 ∧ ∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
        testValues B σ.automorphism (e j) t = 0))
    (he : ∀ t, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∑ i, c i * testValues B₀ 1 (d i) (N.norm t) =
        ∑ j, b j * testValues B σ.automorphism (e j) t) :
    ∑ i, c i * x i = ∑ j, b j * y j := by
  obtain ⟨L, hl, hf, hg⟩ := exists_traceInterpolation hz hn a
  let F (i : I) (t : B.borel.M) := testValues B₀ 1 (d i) (N.norm t)
  let E (j : J) := testValues B σ.automorphism (e j)
  have hF (i) : L (F i) = x i := by
    rcases hx i with h | ⟨h, h'⟩
    · exact hf _ _ h
    exact (hl _ 0 h').trans ((map_zero L).trans h.symm)
  have hE (j) : L (E j) = y j := by
    rcases hy j with h | ⟨h, h'⟩
    · exact hg _ _ h
    exact (hl _ 0 h').trans ((map_zero L).trans h.symm)
  have h : L (∑ i, c i • F i) = L (∑ j, b j • E j) := by
    apply hl
    intro t ht hn'
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F, E] using he t ht hn'
  simpa only [map_sum, map_smul, smul_eq_mul, hF, hE] using h

end CyclicBorelAction.NormComparison
end Langlands.BaseChange.Unitary.PrincipalSeries
