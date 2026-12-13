import Langlands.Algebra.PTorsionHopf.LocalDifferentialCoordinates
import Mathlib.FieldTheory.Perfect

/-! # Splitting over local bialgebras by lifting Frobenius relations -/

noncomputable section

namespace Langlands.Algebra.PTorsionHopf

variable {k A E : Type*} [Field k] [CommRing A] [CommRing E] [Algebra k E] {r : ℕ}
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP E p]

private theorem monomial_of_mem_closure (y : Fin r → E) {z : E}
    (hz : z ∈ Submonoid.closure (Set.range y)) :
    ∃ γ : Fin r → ℕ, (∏ i, y i ^ γ i) = z := by
  induction hz using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  | one => exact ⟨0, by simp⟩
  | mul x z _ _ hx hz =>
    obtain ⟨γ, rfl⟩ := hx
    obtain ⟨δ, rfl⟩ := hz
    exact ⟨γ + δ, by simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]⟩

/-- Over a perfect field, reduce the exponents and absorb the excess
into `p`-th powers of coefficients. -/
theorem exists_sum_pow_mul_reducedMonomial (y : Fin r → E) {z : E}
    (hz : z ∈ Algebra.adjoin k (Set.range y)) :
    ∃ c : (Fin r → Fin p) → E, ∑ γ, c γ ^ p * reducedMonomial p y γ = z := by
  classical
  change z ∈ (Algebra.adjoin k (Set.range y)).toSubmodule at hz
  rw [Algebra.adjoin_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨γ, rfl⟩ := monomial_of_mem_closure y hz
    let δ : Fin r → Fin p := fun i => ⟨γ i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    let t := ∏ i, y i ^ (γ i / p)
    refine ⟨fun ρ => if ρ = δ then t else 0, ?_⟩
    rw [Finset.sum_eq_single δ]
    · simp only [ite_true, t, reducedMonomial]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      change (y i ^ (γ i / p)) ^ p * y i ^ (γ i % p) = y i ^ γ i
      rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    · intro ρ _ hne
      simp [hne, (Fact.out : p.Prime).ne_zero]
    · simp
  | zero => exact ⟨0, by simp [(Fact.out : p.Prime).ne_zero]⟩
  | add z w _ _ hz hw =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨d, rfl⟩ := hw
    exact ⟨fun γ => c γ + d γ, by simp only [add_pow_char, add_mul, Finset.sum_add_distrib]⟩
  | smul a z _ hz =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨b, hb⟩ := (frobeniusEquiv k p).surjective a
    change b ^ p = a at hb
    refine ⟨fun γ => algebraMap k E b * c γ, ?_⟩
    simp only [mul_pow, ← map_pow, hb, mul_assoc, ← Finset.mul_sum, Algebra.smul_def]

section Projection

variable [Algebra k A] (f : E →ₐ[k] A)

/-- If a map reflects vanishing of `p`-th powers, then lifts of coordinates
independent in reduced degrees generate an algebra on which it is injective. -/
theorem injective_on_adjoin_of_reflect_pow (hp : ∀ z, f z ^ p = 0 → z ^ p = 0)
    (y : Fin r → E)
    (hi : LinearIndependent (Algebra.adjoin k (Set.range fun a : A => a ^ p))
      (reducedMonomial p (f ∘ y))) :
    Set.InjOn f (Algebra.adjoin k (Set.range y)) := by
  let S := Algebra.adjoin k (Set.range fun a : A => a ^ p)
  intro z hz w hw he
  suffices z - w = 0 from sub_eq_zero.mp this
  obtain ⟨c, hc⟩ := exists_sum_pow_mul_reducedMonomial p y
    ((Algebra.adjoin k (Set.range y)).sub_mem hz hw)
  let d : (Fin r → Fin p) → S := fun γ =>
    ⟨f (c γ) ^ p, Algebra.subset_adjoin ⟨f (c γ), rfl⟩⟩
  have hd : ∑ γ, d γ • reducedMonomial p (f ∘ y) γ = 0 := by
    have h := congrArg f hc
    rw [map_sum, map_sub, he, sub_self] at h
    simp only [reducedMonomial, map_mul, map_pow, map_prod] at h
    exact h
  have hzero (γ) : c γ ^ p = 0 := hp _ (congrArg Subtype.val
    (Fintype.linearIndependent_iff.mp hi d hd γ))
  rw [← hc]
  simp [hzero]

end Projection

variable [Bialgebra k A] [Module.Finite k A]

/-- A surjection onto a finite bialgebra with nil augmentation ideal admits
a section if it reflects vanishing of `p`-th powers. -/
def localFrobeniusSection (f : E →ₐ[k] A)
    (hnil : ∀ a, Bialgebra.counitAlgHom k A a = 0 → IsNilpotent a)
    (hf : Function.Surjective f) (hp : ∀ z, f z ^ p = 0 → z ^ p = 0) :
    {s : A →ₐ[k] E // ∀ a, f (s a) = a} := by
  classical
  let I := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom
  let : Module.Finite k I := Module.Finite.of_injective (I.subtype.restrictScalars k) I.subtype_injective
  let : Module.Finite k I.Cotangent := Module.Finite.of_surjective
    (I.toCotangent.restrictScalars k) I.toCotangent_surjective
  let b := Module.finBasis k I.Cotangent
  let coords := exists_local_differential_coordinates p hnil b
  let x := coords.choose
  let y := fun i => Function.surjInv hf (x i)
  have hy : f ∘ y = coords.choose := funext fun i => Function.surjInv_eq hf (x i)
  let G := Algebra.adjoin k (Set.range y)
  let π := f.comp G.val
  have hinj : Function.Injective π := by
    have hi := coords.choose_spec.2.2.2
    rw [← hy] at hi
    exact fun z w he => Subtype.ext (injective_on_adjoin_of_reflect_pow p f hp y hi
      z.property w.property he)
  have hsurj : Function.Surjective π := by
    have htop : ⊤ ≤ π.range := by
      rw [← coords.choose_spec.2.2.1, ← hy]
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩, rfl⟩
    exact fun a => htop (show a ∈ (⊤ : Subalgebra k A) from trivial)
  let e := AlgEquiv.ofBijective π ⟨hinj, hsurj⟩
  exact ⟨G.val.comp e.symm.toAlgHom, fun a => e.apply_symm_apply a⟩

end Langlands.Algebra.PTorsionHopf
