import Langlands.Stabilization.Descent.DescentIndividual

/-! # Proof of the comparison for a single triple -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement DescentAssembly Filter
open Endoscopy.Weighted.OrbitalGerm
open scoped Classical

namespace DescentIndividual

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P : DescentPlaces F} {R : Finset P.D.Y} {Y : Family P V R} {h : Y.H}
  {E : Expansion F V} {M : Nonstandard.Presentations} {r : M.Row V}

private def profiles (Y : Family P V R) (h : Y.H) :
    Y.Profiles h ≃ ∀ a : V, Relevant Y h a where
  toFun := Product.entry
  invFun d := ⟨fun a => (d a).val, fun a => (d a).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma product_sum [Fintype (P.Profile V)] [∀ a, Fintype (Relevant Y h a)]
    (c : ∀ a, Relevant Y h a → ℂ) (δ : ∀ a, Relevant Y h a → ℂˣ)
    {J : Type} [Fintype J] (f : J → (a : V) → Relevant Y h a → ℂ) :
    (∑ b, ∏ a, ∑ d, c a d * (δ a d : ℂ) * f b a d) =
    ∑ x : Y.Profiles h, (∏ a, c a (Product.entry x a)) *
      ((∏ a, δ a (Product.entry x a) : ℂˣ) : ℂ) *
      (∑ b, ∏ a, f b a (Product.entry x a)) := by
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm, ← (profiles Y h).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hv : ((∏ a, δ a (Product.entry x a) : ℂˣ) : ℂ) =
      ∏ a, (δ a (Product.entry x a) : ℂ) :=
    map_prod (Units.coeHom ℂ) (fun a => δ a (Product.entry x a)) _
  rw [hv]
  simp only [Finset.prod_mul_distrib, Finset.mul_sum]
  rfl

/-- The local product laws determine the first evaluation without a
component normalization on the second group. -/
theorem germ_sum [Fintype (P.Profile V)] (B : Product Y h r)
    (j : ∀ x : Y.Profiles h, (Y.row h x).J) (hb : B.Laws j) :
    r.first = (↑(Y.o h).τ : ℂ)⁻¹ * ∑ x : Y.Profiles h,
      (Y.c x.val : ℂ) * ((Y.row h x).δ (j x) : ℂ) * (Y.o h).unipotent (Y.row h x).f := by
  obtain ⟨hd, he, hs, hc, hδ, hl⟩ := hb
  let _ := B.finite
  let A := r.model.U.input.stable
  let g := A.classOf (r.model.U.input.ordinary.classOf r.tests.val.1)
  let k := fun x : Y.Profiles h => (Y.c x.val : ℂ) * ((Y.row h x).δ (j x) : ℂ)
  let u := ∑ x : Y.Profiles h, k x • B.pull (Y.row h x).f
  have hgu : g - u ∈ vanishing A B.near := by
    change ∀ᶠ i in B.near, A.eval i (g - u) = 0
    filter_upwards [hl] with i hi
    obtain ⟨h1, h2, h3⟩ := hi
    change A.eval i (g - u) = 0
    rw [map_sub, sub_eq_zero]
    unfold g u k A
    simp only [h1, h3, map_sum, map_smul, smul_eq_mul, hc, hδ, h2]
    exact product_sum B.c B.δ (B.right i)
  have hval := (Submodule.mem_dualAnnihilator B.D).mp hd _ hgu
  rw [map_sub, sub_eq_zero] at hval
  have hfirst : r.first = B.D g := by
    unfold Nonstandard.Presentations.Row.first
    rw [← he]
    rfl
  rw [hfirst, hval, Finset.mul_sum]
  unfold u k
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := LinearMap.congr_fun hs (Y.row h x).f
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hx
  rw [map_smul, smul_eq_mul, hx]
  ring

private lemma unweight (j : E.Index) (D : Dist (E.S.input (E.child j).val).ordinary)
    (f : (E.S.input E.i).ordinary.Q) :
    E.weighted j D f = (coefficient E j : ℂ) * D (transfer E j f) := by
  cases j with
  | inl j => rfl
  | inr h =>
    simp [Expansion.weighted, coefficient, transfer]
    rfl

private lemma cancel (o i m det τ vol τ' : ℝ) (n k : ℕ) (a b : ℂ) (ha : a ≠ 0)
    (ht : τ' ≠ 0) (hi : i * o = det⁻¹ * τ * τ'⁻¹ * (n : ℝ)⁻¹ * k) :
    (o : ℂ) * ((i : ℂ) * ((m : ℂ) * a * (↑(τ' * vol⁻¹) * a⁻¹ * b))) =
      (↑(Tamagawa.descentConstant det τ vol n k) : ℂ) * m * b := by
  have ht' : (τ' : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm o i, hi, Tamagawa.descentConstant]
  push_cast
  field_simp

private lemma factors_eval (L : E.Torus) (p : Pair E.C) (t : L.Triple p)
    (f : (E.S.input E.i).ordinary.Q) (ht : Factors Y h r L p t f) :
    L.contribution p t f = (Y.C : ℂ) * Nat.card (Y.o h).weyl * r.second := by
  let j := L.q t.1
  let q := t.2.val
  let K := E.H (E.child j).val
  obtain ⟨⟨ew⟩, det, τ, vol, τ', n, k, ht', hC, hi, hd⟩ := ht
  have : Nonempty (K.fix q) :=
    ⟨⟨1, by simp [Chambers.fix, Chambers.Aligned, Chambers.Carries, Intertwines]⟩⟩
  have hn : (Nat.card (K.fix q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hC, Expansion.Torus.contribution]
  simp only [LinearMap.smul_apply, smul_eq_mul, unweight, weight, hd, Nat.card_congr ew]
  simpa only [Complex.ofReal_natCast, Complex.ofReal_ratCast] using
    cancel _ _ (Nat.card (Y.o h).weyl) _ _ _ _ _ _ _ r.second hn ht' hi

end DescentIndividual

open DescentIndividual

theorem descentIndividual : DescentIndividualStatement := by
  intro hns F _ _ V E L p P _ R Y π e f M hbelow hdata h t
  obtain ⟨r, B, hb, ht, hl⟩ := hdata h t
  have hr := (hns.2 M _ hbelow F V Unit (fun _ => r) (fun _ => 1) (fun _ => hb)).1 ()
  rw [factors_eval L p t.val f ht, hr, germ_sum B (fun x => e h x t) hl, Occurrence.factor]
  ring

end Langlands.Stabilization.Descent
