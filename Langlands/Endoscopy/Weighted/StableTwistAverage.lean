import Langlands.Endoscopy.Weighted.LabelledPointFibres
import Langlands.Ngo.Nonstandard.StableTrace
import Langlands.Ngo.Counting.SchemeAverageProof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The trivial Fourier coefficient of twisted fixed-point counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj Classical
universe u v w x y t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

namespace TwistAverage
variable {S : Type*} [AddCommGroup S] [Fintype S] (f : S → ℂ)

/-- Fourier coefficients with the minus sign in the projector. -/
def coefficient (ψ : AddChar S ℂ) : ℂ := (∑ l, ψ (-l) * f l) / (Nat.card S : ℂ)

theorem trivial : coefficient f 1 = (∑ l, f l) / (Nat.card S : ℂ) := by
  simp [coefficient]

theorem evaluate (l : S) : ∑ ψ : AddChar S ℂ, ψ l * coefficient f ψ = f l := by
  unfold coefficient
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Nat.card_eq_fintype_card]
  have hn : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact mul_div_cancel_left₀ _ hn

theorem quotient {B : Type*} [Group B] [Fintype B] (π : B →* Multiplicative S)
    (hπ : Function.Surjective π) :
    (∑ b, f (π b).toAdd) / (Nat.card B : ℂ) = coefficient f 1 := by
  have h (l : S) : ∑ b, f (l + (π b).toAdd) = ∑ b, f (π b).toAdd := by
    obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd l)
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun b => ?_
    change _ = f (π (g * b)).toAdd
    rw [map_mul, hg]
    rfl
  have ht (b : B) : ∑ l, f (l + (π b).toAdd) = ∑ l, f l :=
    Fintype.sum_equiv (Equiv.addRight (π b).toAdd) _ _ fun _ => rfl
  have hb : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [trivial, div_eq_div_iff hb hs]
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (l : S) (b : B) => f (l + (π b).toAdd))
  simp only [h, ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at e
  exact (mul_comm _ _).trans (e.trans (mul_comm _ _))

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X) (j : PadicAlgCl ℓ ≃+* ℂ)
  (π : componentGroup k G →* Multiplicative S) (hπ : Function.Surjective π)
  (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G))

/-- The numbers counted by the twists depend only on their image in `S`. -/
def FixedCounts : Prop :=
  letI := geometricAction k G a
  ∀ g, (Nat.card (FixedTwist (s g) (pointFrobenius k X)) : ℂ) = f (π g).toAdd

include hs hπ in
theorem stable (hc : FixedCounts f k G a π s) :
    coefficient f 1 = j (stableTrace ℓ k G a) := by
  let := geometricAction k G a
  obtain ⟨-, F, hf, h⟩ := schemeAverage k G X a
  let := F
  have he := h s hs ℂ 1 (fun _ => rfl)
  rw [stableTrace_eq ℓ k G a hf j, ← quotient f π hπ]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul] at he
  unfold FixedCounts at hc
  simp_rw [hc] at he
  exact he.symm

open GMFamily
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} U} {A : B.ChamberCells R}
  (H : A.UnitCoeffLabels) (P : parabolics R U) (L : Submodule ℝ E) (Q : Finset E)
  (Γ : AddSubgroup ↥(U ⊓ Lᗮ)) [DiscreteTopology Γ] (i : B.C → S) (ξ : ↥(U ⊓ Lᗮ))

include hs hπ in
/-- Produce the based point counts with the cohomological stable trace as
their trivial coefficient from the decomposition of the individual twists. -/
theorem points (b : ℂ) (q r : ℕ) (D : Type x) [Category.{v} D]
    (hD : GroupoidCardinality.IsFinite D) (hd : stableCard hD = b * (q : ℂ) ^ r * H.factor)
    (C : S → Type x) [∀ l, Category.{y} (C l)]
    (e : ∀ l, C l ≌ Discrete (Σ p, H.hitLabels P L Q Γ i ξ l p) × D)
    (hc : FixedCounts (fun l => stableCard (PointFibres.finite_of_labels _ (e l) hD)) k G a π s) :
    ∃ Y : (A.based P).TwistedPoints.{x,y} L Q Γ i 1 b q r ξ, Y.trace 1 = j (stableTrace ℓ k G a) := by
  let m := fun l => stableCard (PointFibres.finite_of_labels _ (e l) hD)
  refine ⟨H.twistedPoints b q r D hD hd C e (coefficient m) (evaluate m), ?_⟩
  exact stable m ℓ k G a j π hπ s hs hc

end TwistAverage
end Langlands.Endoscopy.Weighted
