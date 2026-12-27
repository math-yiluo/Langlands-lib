import Langlands.Endoscopy.GenericIntertwining.CenteredDecomposition
import Langlands.Endoscopy.GenericIntertwining.PairTransport

/-! # Opposite gamma factors and the two half-shifted epsilon values -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureGammaAnalytic
open CommonClosureSpectral
open Langlands.Endoscopy.LocalFactor ConductorExponent
open Ramification.Padic Ramification.HerbrandBridge

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

namespace Conventions

section General
variable {E : Extension F} (C : Conventions.{u,v} F E)
    (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)

def gamma (s : ℂ) : ℂ := gammaExpression F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ s

def half (s : ℂ) : ℂˣ :=
  conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ (s + 1 / 2)

theorem gamma_eq (s : ℂ) : C.gamma A hA s =
    (conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ s : ℂ) *
      pairL F E A.dual C.Φ (1 - s) / pairL F E A C.Φ s := by
  change _ * pairDenominator F E A C.Φ s / pairDenominator F E A.dual C.Φ (1 - s) =
    _ * (pairDenominator F E A.dual C.Φ (1 - s))⁻¹ / (pairDenominator F E A C.Φ s)⁻¹
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_right_comm]

theorem gamma_mul_rankOne {s : ℂ}
    (h : pairL F E A C.Φ s ≠ 0) : C.gamma A hA s * rankOneFactor C A hA s =
    (C.half A hA s : ℂ) * pairL F E A.dual C.Φ (1 - s) / pairL F E A C.Φ (1 + s) := by
  rw [C.gamma_eq, rankOneFactor, half]
  generalize he : conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ s = e
  generalize hx : pairL F E A C.Φ s = x at *
  rw [div_mul_div_comm, mul_mul_mul_comm, ← mul_assoc x (e : ℂ),
    mul_comm x (e : ℂ), mul_div_mul_left _ _ (mul_ne_zero (Units.ne_zero e) h), mul_comm]

theorem pairL_ne (a : ℂ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), pairL F E A C.Φ (a + s) ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (shifted_meromorphic _ _ (card_gt_one F E) a 0)).mp
      (shifted_finiteOrder _ _ (card_gt_one F E) a 0)

variable {A} {B : Pair.{u,v} F E} (hB : B.toFiniteRepresentation.IsContinuous)

def oppositeDual (i : WeilDeligneRepresentation.Equiv A.dual B) :
    WeilDeligneRepresentation.Equiv B.dual A :=
  (WeilDeligneRepresentation.dualEquiv i).trans (PairAssembly.orient_neg A true).symm

theorem gamma_pair (i : WeilDeligneRepresentation.Equiv A.dual B) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.gamma A hA s * C.gamma B hB (-s) *
      (rankOneFactor C B hB (-s) * rankOneFactor C A hA s) =
      (C.half A hA s : ℂ) * (C.half B hB (-s) : ℂ) := by
  have hn : Tendsto (fun s : ℂ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [neg_zero] using
        ((continuous_neg.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr hz
  filter_upwards [C.pairL_ne A 0, C.pairL_ne A 1, hn.eventually (C.pairL_ne B 0),
    hn.eventually (C.pairL_ne B 1)] with s ha ha' hb hb'
  simp only [zero_add] at ha hb
  rw [mul_comm (rankOneFactor C B hB (-s)), mul_mul_mul_comm,
    C.gamma_mul_rankOne A hA ha, C.gamma_mul_rankOne B hB hb,
    Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E i,
    Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E (oppositeDual i),
    sub_neg_eq_add, sub_eq_add_neg]
  field_simp

end General

variable (C : Conventions.{u,v} F (base F)) {A B : Pair.{u,v} F (base F)}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)

/-- Opposite shifts of equal conductors cancel, leaving the two root numbers. -/
theorem half_opposite (i : WeilDeligneRepresentation.Equiv A.dual B)
    (d : CenteredDecomposition A) (s : ℂ) :
    (C.half A hA s : ℂ) * (C.half B hB (-s) : ℂ) =
      (C.half A hA 0 : ℂ) * (C.half B hB 0 : ℂ) := by
  have hd : A.dual.toFiniteRepresentation.IsContinuous :=
    (FiniteRepresentation.isContinuous_dual_iff _).mpr hA
  let P : Presentation.{u,v} F A.toFiniteRepresentation := chosenInertiaPresentation F _
    (FiniteRepresentation.isContinuous_restrict _ (baseInclusion F).continuous hA)
  have hs := weilInertiaRestriction_surjective F P.extension
  let I := CommonClosureWeilDeligne.inertia F (base F)
  have hk : (A.inertiaKernelRepresentation I).rank = (A.dual.inertiaKernelRepresentation I).rank := by
    obtain ⟨n, b, c, _⟩ := d.conjugateDual.matrices I C.Φ.val
    exact (b.equiv c (Equiv.refl _)).finrank_eq
  have he := fullExponent_dual (A := A) C P hs hk
  have ha := epsilon_shift_ratio C A hA P hs (1/2) s
  have hb := epsilon_shift_ratio C A.dual hd (dualPresentation P) hs (1/2) (-s)
  rw [← he, mul_neg, Complex.cpow_neg] at hb
  rw [← div_eq_one_iff_eq (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)), ← div_mul_div_comm]
  unfold half
  rw [← conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε _ C.ψ C.μ.val hd hB i,
    ← conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε _ C.ψ C.μ.val hd hB i,
    zero_add, add_comm s, add_comm (-s), hb, ← ha]
  exact mul_inv_cancel₀ (div_ne_zero (Units.ne_zero _) (Units.ne_zero _))

theorem gamma_opposite (i : WeilDeligneRepresentation.Equiv A.dual B)
    (d : CenteredDecomposition A) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.gamma A hA s * C.gamma B hB (-s) *
      (rankOneFactor C B hB (-s) * rankOneFactor C A hA s) =
      (C.half A hA 0 : ℂ) * (C.half B hB 0 : ℂ) :=
  (C.gamma_pair hA hB i).mono fun s hs => hs.trans (C.half_opposite hA hB i d s)

end Conventions
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
