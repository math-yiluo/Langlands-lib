import Langlands.Ngo.Counting.SchemeAverage
import Langlands.Ngo.Counting.ComponentAverage
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof

/-! # The finite component average for a scheme action -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- A periodic twist in a torsion group gives a uniform period on its fixed locus. -/
private theorem finiteFixedTwist {P : Type u} [Group P] {M : Type v} [MulAction P M]
    {σ : P ≃* P} {τ : M ≃ M} (he : ∀ h x, τ (h • x) = σ h • τ x)
    (ht : ∀ q : P, IsOfFinOrder q)
    (hf : ∀ i : ℕ, Finite {x : M // (τ : M → M)^[i + 1] x = x})
    (p : P) (hp : ∃ n : ℕ, 0 < n ∧ (σ : P → P)^[n] p = p) :
    Finite (FixedTwist p τ) := by
  -- The same product works for every point, and the new twist is the translate of p.
  have step (i : ℕ) : ∃ q : P, ∀ x : M, p • τ x = x →
      q • (τ : M → M)^[i] x = x ∧
      (σ : P → P)^[i] p • τ ((τ : M → M)^[i] x) = (τ : M → M)^[i] x := by
    induction i with
    | zero => exact ⟨1, fun x hx => ⟨one_smul P x, hx⟩⟩
    | succ i ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨p * σ q, fun x hx => ?_⟩
      obtain ⟨h₁, h₂⟩ := hq x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · rw [mul_smul, ← he, h₁, hx]
      · rw [← he, h₂]
  obtain ⟨n, hn, hnp⟩ := hp
  obtain ⟨q, hq⟩ := step n
  rw [hnp] at hq
  -- At a period of p the second identity says that τ^[n] preserves the twisted locus.
  have blocks (j : ℕ) (x : M) (hx : p • τ x = x) : q ^ j • (τ : M → M)^[n * j] x = x := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, pow_succ', mul_smul,
        ih _ (hq x hx).2, (hq x hx).1]
  obtain ⟨m, hm, hqm⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht q)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hm).ne'
  have incl (x : FixedTwist p τ) : (τ : M → M)^[i + 1] x.val = x.val := by
    simpa only [hi, hqm, one_smul] using blocks m x.val x.property
  have hfixed := hf i
  exact Finite.of_injective (fun x : FixedTwist p τ =>
    (⟨x.val, incl x⟩ : {x : M // (τ : M → M)^[i + 1] x = x}))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- Finiteness of the twisted groupoid and the component average with the
rational order of the neutral group as normalizing factor. -/
theorem schemeAverage : SchemeAverageStatement.{u, w} := by
  classical
  intro k _ _ G _ hG X _ _ a
  let act := geometricAction k G a
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ := pointFrobenius k X
  obtain ⟨hc, hB, _, ρ, _, hρ, _⟩ := pointComponents k G
  let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have heq (p) : c (σ p) = ρ frob (c p) := hρ frob p
  have hcomp := hB hG
  let f := Fintype.ofFinite (componentGroup k G)
  obtain ⟨_, _, ht, hLang, hrat, e, _⟩ := neutralPoint k G
  have hker : Finite (FixedKernel c σ) := Finite.of_equiv _ e
  have htors (q : geometricPoints k G) : IsOfFinOrder q := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (c q))
    exact (isOfFinOrder_pow.mp (ht (q ^ n) (by rw [map_pow]; exact h))).resolve_right hn.ne'
  have hperiod := (finiteFieldPoint k G.X).2.1
  have hfixed := (finiteFieldPoint k X).2.2.2
  have hfin (p : geometricPoints k G) : Finite (FixedTwist p τ) :=
    finiteFixedTwist (geometricAction_frobenius k G a) htors hfixed p (hperiod p).2
  have average (s) (hs : Function.RightInverse s c) :=
    componentAverage.{u, u, u, w} _ _ σ τ (geometricAction_frobenius k G a)
      _ (ρ frob) c heq s hs hLang hker (fun b => hfin (s b))
  -- Use one section for finiteness and the given section for the identity.
  obtain ⟨s₀, hs₀⟩ := hc.hasRightInverse
  obtain ⟨h, _⟩ := average s₀ hs₀
  refine ⟨hfin, f, h, ?_⟩
  intro s hs K _ _ κ hκ
  have hinv (b) : κ (ρ frob b) = κ b := by
    obtain ⟨p, rfl⟩ := hc b
    rw [← heq]
    exact hκ p
  obtain ⟨_, hsum⟩ := average s hs
  rw [Nat.card_congr e]
  exact hsum K κ hinv

end Langlands.Ngo.Counting
