import Langlands.Representation.RealReductive.ZuckermanOppositeBasis

/-! # A weight signature criterion for Zuckerman unitarity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair MeasureTheory RealReductiveGroup
open Langlands.Algebra.HarishChandra Module FiniteVectors CochainFamily

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

section Shift

variable {A I J : Type*} [AddCommGroup A] [Fintype J] (α : I → A) (β : J → A)

theorem pairedEuler_shift_sum (d : A → ℤ) (l : List I) (χ : A) :
    pairedEuler α (fun ψ => ∑ j, d (ψ + β j)) l χ = ∑ j, pairedEuler α d l (χ + β j) := by
  induction l generalizing χ with
  | nil => rfl
  | cons i l ih =>
    rw [pairedEuler, ih, ih, ih, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairedEuler, add_right_comm χ (β j), sub_add_eq_add_sub]

theorem pairedDifference_shift_sum (n : A → ℤ) (l : List I) (χ : A) :
    pairedDifference α (fun ψ => ∑ j, n (ψ + β j)) l χ = ∑ j, pairedDifference α n l (χ + β j) := by
  induction l generalizing χ with
  | nil => rfl
  | cons i l ih =>
    rw [pairedDifference, ih, ih, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairedDifference, add_right_comm χ (β j), sub_add_eq_add_sub]

end Shift

section Signature

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- Finite orthogonal coefficient weight spaces and matching dimension bounds
for the two signs of the real diagonal. -/
structure WeightSignature (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L)
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (n : (s →ₗ[ℂ] ℂ) → ℤ) : Prop where
  finite : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ)
  orthogonal : ∀ χ ψ : s →ₗ[ℂ] ℂ, χ ≠ ψ → ∀ x ∈ lieHomWeightSpace π χ,
    ∀ y ∈ lieHomWeightSpace π ψ, B x y = 0
  bound : ∀ (χ : s →ₗ[ℂ] ℂ) (a : ℤ), a = 1 ∨ a = -1 →
    PositiveBound (fun v : lieHomWeightSpace π χ => a * (B v.val v.val).re) (a * n χ)

end Signature

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ R.kAlgebra}
  {I J : Type*} [Fintype I] [Fintype J] (D : OppositeBasis s (compactConj R) I)
  {n : (s →ₗ[ℂ] ℂ) → ℤ} (hB : R.IsInvariantHermitian d B)
  (hs : ∀ X ∈ s, compactConj R X ∈ s)
  (hn : WeightSignature (d.comp R.kAlgebra.incl) s B n)
  (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (b : Basis J ℂ E.Space) (β : J → s →ₗ[ℂ] ℂ)
  (hb : ∀ j (X : s), E.lieAction (X : R.kAlgebra) (b j) = β j X • b j)
  (e : E.Space) (he : orbitSpan E.groupAction e = ⊤)

private theorem haarForm_scale (a : ℤ) (f g : functions R V) :
    (haarForm R ((a : ℂ) • B) f g).re = a * (haarForm R B f g).re := by
  simp only [haarForm_apply, LinearMap.smul_apply, integral_const_mul, smul_eq_mul, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

include hn he hb in
theorem WeightSignature.compact_bound (χ : s →ₗ[ℂ] ℂ) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    PositiveBound (fun p : lieHomWeightSpace (homAction d E) χ =>
      a * (haarForm R B (coeff E p.val e) (coeff E p.val e)).re) (a * ∑ j, n (χ + β j)) := by
  have h := positiveBound_homWeight ((a : ℂ) • B) E e he d s b β hb hn.finite
    (fun μ ν hμν x hx y hy => by simp [hn.orthogonal μ ν hμν x hx y hy])
    (fun μ => a * n μ) (fun μ => by
      simpa only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero] using hn.bound μ a ha) χ
  simpa only [haarForm_scale, Finset.mul_sum] using h

variable (hd : ∀ χ, pairedEuler D.α (fun ψ => finrank ℂ (lieHomWeightSpace
    (d.comp R.kAlgebra.incl) ψ)) Finset.univ.toList χ ≤
    pairedDifference D.α n Finset.univ.toList χ)

omit [FiniteDimensional ℂ E.Space] in
include hn hb hd in
theorem WeightSignature.compact_comparison :
    D.euler (fun χ => finrank ℂ (lieHomWeightSpace (homAction d E) χ)) ≤
      D.difference (fun χ => ∑ j, n (χ + β j)) := by
  have heq : (fun χ : s →ₗ[ℂ] ℂ => (finrank ℂ (lieHomWeightSpace (homAction d E) χ) : ℤ)) =
      fun χ => ∑ j, (finrank ℂ (lieHomWeightSpace (d.comp R.kAlgebra.incl) (χ + β j)) : ℤ) := by
    funext χ
    rw [homAction, (hom_weight_formula (d.comp R.kAlgebra.incl) E.lieAction s b β hb hn.finite χ).2,
      Nat.cast_sum]
  unfold OppositeBasis.euler OppositeBasis.difference
  rw [heq, pairedEuler_shift_sum D.α β (fun ψ => finrank ℂ (lieHomWeightSpace (d.comp R.kAlgebra.incl) ψ)),
    pairedDifference_shift_sum D.α β n]
  exact Finset.sum_le_sum fun _ _ => hd _

include hn he hb hd in
theorem WeightSignature.compact_positive
    (hv : ∀ i, i ≠ Fintype.card I → Subsingleton (relativeLieAlgebraCohomology (homAction d E) s i))
    (x : relativeLieAlgebraCohomology (homAction d E) s (Fintype.card I)) (hx : x ≠ 0) :
    0 < (reversalSign (Fintype.card I) *
      (compactPairing (haarExteriorPairing B hB hs D.good) E e).pairing
        (Fintype.card I) (Fintype.card I) x x).re := by
  refine D.positive (compactPairing (haarExteriorPairing B hB hs D.good) E e) rfl rfl
    (fun χ => ∑ j, n (χ + β j)) ?_ ?_ hv ?_ x hx
  · intro χ
    exact (hom_weight_formula (d.comp R.kAlgebra.incl) E.lieAction s b β hb hn.finite χ).1
  · exact WeightSignature.compact_bound hn E b β hb e he
  · exact WeightSignature.compact_comparison D hn E b β hb hd

include hB hs hn hd in
/-- The middle Zuckerman module is unitarizable given a matching weight
signature, the numerical comparison, compact weight bases and concentration. -/
theorem WeightSignature.unitarizable
    (hbase : ∀ (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space],
      ∃ (k : ℕ) (u : Basis (Fin k) ℂ F.Space) (γ : Fin k → s →ₗ[ℂ] ℂ),
        ∀ j (X : s), F.lieAction (X : R.kAlgebra) (u j) = γ j X • u j)
    (hv : ∀ (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space],
      ∀ i, i ≠ Fintype.card I → Subsingleton (relativeLieAlgebraCohomology (homAction d F) s i)) :
    R.harishChandraPair.IsUnitarizable (groupAction d s (Fintype.card I))
      (lieAction d s (Fintype.card I)) := by
  apply haarExteriorPairing_unitarizable B hB hs D.good (reversalSign (Fintype.card I))
  apply positive_of_compactPairing
  intro F hF a ha z hz
  obtain ⟨k, u, γ, hu⟩ := hbase F
  exact WeightSignature.compact_positive D hB hs hn F u γ hu a ha hd (hv F) z hz

end Langlands.RealReductive.Zuckerman
