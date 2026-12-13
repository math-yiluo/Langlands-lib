import Langlands.Covering.KazhdanPatterson.KPTraceScalarOrbits

/-! # Comparison after summing over rational scalars -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open JacquetLanglands
open scoped Classical

section Counting
variable {G X B : Type*} [Group G] (t : G → X → X) (x : X)
  (mul : ∀ a b, t (a * b) x = t a (t b x)) (inj : ∀ a, Function.Injective (t a))
  (tag : X → B) (s : B) (orbit : ∀ y, tag y = s ↔ ∃ a, t a x = y)

include mul inj orbit in
private theorem exists_orbit_equiv :
    ∃ e : (tag ⁻¹' {s}) × {a : G // t a x = x} ≃ G, ∀ z, t (e z) x = z.1.val := by
  choose k hk using (fun y : tag ⁻¹' {s} => (orbit y.val).mp y.property)
  let p : (tag ⁻¹' {s}) × {a : G // t a x = x} → G := fun z => k z.1 * z.2.val
  have hp (z) : t (p z) x = z.1.val := by unfold p; rw [mul, z.2.property, hk]
  refine ⟨Equiv.ofBijective p ⟨?_, ?_⟩, hp⟩
  · rintro ⟨y, a⟩ ⟨z, b⟩ he
    have hy : y = z := Subtype.ext ((hp (y, a)).symm.trans
      ((congrArg (fun g => t g x) he).trans (hp (z, b))))
    subst z
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show k y * a.val = k y * b.val from he)))
  · intro a
    let y : tag ⁻¹' {s} := ⟨t a x, (orbit _).mpr ⟨a, rfl⟩⟩
    have he : t ((k y)⁻¹ * a) x = x := by
      apply inj (k y)
      rw [← mul, mul_inv_cancel_left, hk]
    exact ⟨(y, ⟨_, he⟩), mul_inv_cancel_left (k y) a⟩

include mul inj orbit in
private theorem scalar_sum (f : X → ℂ) (hf : Summable f)
    (hc : 0 < Nat.card {a : G // t a x = x}) :
    Summable (fun a => f (t a x)) ∧ ∑' a, f (t a x) =
      (Nat.card {a : G // t a x = x} : ℂ) * ∑' y : tag ⁻¹' {s}, f y.val := by
  obtain ⟨e, he⟩ := exists_orbit_equiv t x mul inj tag s orbit
  let S := {a : G // t a x = x}
  let := Nat.finite_of_card_ne_zero hc.ne'
  let := Fintype.ofFinite S
  let F : (tag ⁻¹' {s}) × S → ℂ := fun z => f z.1.val
  have hF : Summable F := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [F, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (hf.norm.subtype _).mul_left _
  have he' : (fun a => f (t a x)) ∘ e = F := funext fun z => congrArg f (he z)
  constructor
  · exact e.summable_iff.mp (he'.symm ▸ hF)
  · rw [← e.tsum_eq (fun a => f (t a x))]
    change ∑' z, ((fun a => f (t a x)) ∘ e) z = _
    rw [he', hF.tsum_prod]
    simp only [F, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, tsum_mul_left]
    rfl
end Counting

variable {K : Type} [Field K] [CharZero K] {n r : ℕ} [NeZero n] {c : ℤ}
local notation "C" => ConjClasses (GeneralLinear r K)
local notation "A" => kpTraceCentralScalars Kˣ n r c

/-- The sum of a linear class function over rational scalars. -/
def kpTraceLinearScalarSum (f : C → ℂ) (x : GeneralLinear r K) : ℂ :=
  ∑' u : Kˣ, f (ConjClasses.mk (scalar u * x))

/-- Sum over the central rational scalars on the covering side. -/
def kpTraceCoverScalarSum (n : ℕ) (c : ℤ) (g : C → ℂ) (x : GeneralLinear r K) : ℂ :=
  ∑' a : kpTraceCentralScalars Kˣ n r c, g (ConjClasses.mk (scalar a.val * x ^ n))

theorem kpTrace_scalar_sums (hζ : (primitiveRoots n K).Nonempty) (hr : 0 < r)
    (f g : C → ℂ) (hf : Summable f) (hg : Summable g)
    (x : GeneralLinear r K) (hx : IsRegularElliptic (x ^ n)) :
    let L := kpTraceScalarOrbit (K := K) (r := r) n c ∘ kpTraceClassPower n
    let R := kpTraceScalarOrbit (K := K) (r := r) n c
    let s := R (ConjClasses.mk (x ^ n))
    let m := (Nat.card {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} : ℂ)
    Summable (fun u : Kˣ => f (ConjClasses.mk (scalar u * x))) ∧
    Summable (fun a : A => g (ConjClasses.mk (scalar a.val * x ^ n))) ∧
    kpTraceLinearScalarSum f x = m * ∑' y : L ⁻¹' {s}, f y.val ∧
    kpTraceCoverScalarSum n c g x = m * ∑' y : R ⁻¹' {s}, g y.val := by
  intro L R s m
  have hp := kpTrace_stabilizer_card_pos x hr
  have hl := scalar_sum kpTraceClassTranslate (ConjClasses.mk x)
    (fun a b => kpTraceClassTranslate_mul a b _) kpTraceClassTranslate_injective L s
    (kpTrace_linear_orbit_iff hζ x hx) f hf hp
  have he := kpTrace_stabilizer_card hζ x hx c
  have hg' := scalar_sum (fun a : A => kpTraceClassTranslate a.val) (ConjClasses.mk (x ^ n))
    (fun a b => kpTraceClassTranslate_mul a.val b.val _) (fun a => kpTraceClassTranslate_injective _)
    R s (kpTraceScalarOrbit_eq_iff _) g hg (he ▸ hp)
  refine ⟨hl.1, hg'.1, hl.2, ?_⟩
  unfold m
  rw [he]
  exact hg'.2

/-- Compare the two class sums using the matching identity after summing over
all rational scalars on each side. -/
theorem kpTrace_geometric_sum_of_scalar_sums (hζ : (primitiveRoots n K).Nonempty) (hr : 0 < r)
    (f g : C → ℂ) (hf : Summable f) (hg : Summable g)
    (hs : Function.support f ⊆ Set.range (kpTraceRootIndex (K := K) (n := n) (r := r)))
    (ht : Function.support g ⊆ Set.range (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c)))
    (hm : ∀ x : GeneralLinear r K, IsRegularElliptic (x ^ n) →
      kpTraceCoverScalarSum n c g x = kpTraceLinearScalarSum f x) :
    ∑' i, g i = ∑' i, f i := by
  let R := kpTraceScalarOrbit (K := K) (r := r) n c
  let L := R ∘ kpTraceClassPower n
  rw [← (hg.hasSum.tsum_fiberwise R).tsum_eq, ← (hf.hasSum.tsum_fiberwise L).tsum_eq]
  apply tsum_congr
  intro s
  by_cases h : ∃ x : GeneralLinear r K, IsRegularElliptic (x ^ n) ∧ R (ConjClasses.mk (x ^ n)) = s
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨_, _, hl, hg'⟩ := kpTrace_scalar_sums (c := c) hζ hr f g hf hg x hx
    have he := hm x hx
    rw [hg', hl] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (kpTrace_stabilizer_card_pos x hr).ne') he
  · have hL : ∀ y : L ⁻¹' {s}, f y.val = 0 := by
      intro y
      by_contra hn
      obtain ⟨⟨X, D⟩, hy⟩ := hs (show y.val ∈ Function.support f from hn)
      obtain ⟨x, hx, _, he⟩ := kpTraceRoots.exists_rep X D
      apply h
      refine ⟨x, he, ?_⟩
      change L (ConjClasses.mk x) = s
      rw [hx.trans hy]
      exact y.property
    have hR : ∀ y : R ⁻¹' {s}, g y.val = 0 := by
      intro y
      by_contra hn
      obtain ⟨⟨a, X⟩, hy⟩ := ht (show y.val ∈ Function.support g from hn)
      obtain ⟨x, hx, he⟩ := X.property
      apply h
      refine ⟨x, hx, ?_⟩
      rw [he]
      have hr' : R y.val = R X.val := (kpTraceScalarOrbit_eq_iff _ _).mpr ⟨⟨a.rep, a.rep_mem⟩, hy⟩
      exact hr'.symm.trans y.property
    rw [tsum_congr hR, tsum_congr hL, tsum_zero, tsum_zero]

end Langlands.KazhdanPatterson
