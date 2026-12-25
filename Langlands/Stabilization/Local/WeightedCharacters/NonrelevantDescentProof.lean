import Langlands.Stabilization.Local.WeightedCharacters.NonrelevantDescent

/-! # Proof of cancellation at a nonrelevant inducing Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Weighted MeasureTheory Classical Finset

universe u v w k r i e y x

private lemma cancel_average {I : Type*} [Fintype I] [Nonempty I] (a : ℂ)
    (h : (∑ _ : I, a) = 0) : a = 0 := by
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

namespace AuxiliaryTwists

variable {Z : Type} [CommGroup Z] (A : AuxiliaryTwists.{x} Z) (σ : Module.Dual ℂ A.cusp)

lemma sum_character (t : A.X) (ht : t ∈ A.elliptic) : ∑ j, A.χ t j = 0 := by
  obtain ⟨j, hj⟩ := A.separates t ht
  have h : A.χ t j * (∑ i, A.χ t i) = ∑ i, A.χ t i := by
    rw [mul_sum]
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft j) (A.χ t)
  exact (mul_eq_zero.mp (show (A.χ t j - 1) * (∑ i, A.χ t i) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hj)

lemma sum_action (z : Z) (f : A.cusp) : ∑ j, A.act j z f = 0 := by
  apply Subtype.ext
  funext t
  rw [Submodule.coe_sum, Finset.sum_apply]
  change (∑ j, (A.act j z f : A.X → ℂ) t) = 0
  by_cases ht : t ∈ A.elliptic
  · simp only [A.multiplier _ _ _ t ht, map_mul, ← sum_mul, A.sum_character t ht, zero_mul]
  · exact sum_eq_zero fun j _ => A.support _ t ht

lemma sum_dual (z : Z) : ∑ j, A.dual σ j z = 0 := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  change (∑ j, σ (A.act j z f)) = 0
  rw [← map_sum, A.sum_action, map_zero]

lemma sum_translated [Fintype Z] (F : Module.Dual ℂ (Module.Dual ℂ A.cusp)) (a : Z → ℂ)
    (ha : ∀ j z, a (A.lift j * z) = F (A.dual σ j z)) : ∑ z, a z = 0 := by
  apply cancel_average (I := A.J)
  calc
    _ = ∑ j, ∑ z, a (A.lift j * z) :=
      sum_congr rfl fun j _ => (Equiv.sum_comp (Equiv.mulLeft (A.lift j)) a).symm
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun z _ => ?_
      simp only [ha, ← map_sum, A.sum_dual, map_zero]

end AuxiliaryTwists

namespace EllipticBlock

variable {W : Type k} [Group W] [TopologicalSpace W] {T : Type} [CommGroup T]
    {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
    {P : NonrelevantTests T R} (f : P.source.Q)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : EllipticBlock.{u,v,k,r,i,e,y} P E)

lemma sum_value (h : B.Transport.{u,v,k,r,i,e,y,x} f) (s : T ⧸ P.A) (hs : s ∈ B.active)
    (t : B.Y) : ∑ z : B.Z, B.value f (z.val * s) t = 0 := by
  obtain ⟨A, σ, hA⟩ := h s hs
  obtain ⟨F, hF⟩ := hA t
  exact A.sum_translated σ F (fun z => B.value f (z.val * s) t) hF

lemma sum_integral (h : B.Compatible.{u,v,k,r,i,e,y,x} f) (s : T ⧸ P.A) (hs : s ∈ B.active) :
    ∑ z : B.Z, ∫ t, B.value f (z.val * s) t ∂B.μ = 0 := by
  have hi : ∀ z : B.Z, z ∈ univ → Integrable (B.value f (z.val * s)) B.μ :=
    fun z _ => h.2.1 _ (B.period z s hs)
  rw [← integral_finsetSum univ hi]
  simp only [B.sum_value f h.2.2 s hs, integral_zero]

lemma translate_sum (a : (T ⧸ P.A) → ℂ) (z : B.Z) :
    ∑ s ∈ B.active, a (z.val * s) = ∑ s ∈ B.active, a s := by
  refine sum_nbij' (z.val * ·) (z.val⁻¹ * ·) (B.period z) (B.period z⁻¹) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => inv_mul_cancel_left _ _
  · exact fun _ _ => mul_inv_cancel_left _ _

variable [FiniteDimensional ℝ E]

lemma weight_eq (s : T ⧸ P.A) (hs : s ∈ B.active) :
    (P.G s).weight P.M * B.term f s =
      B.scalar * (descentD B.aG B.aR B.aM B.aL : ℂ) * B.X s * ∫ t, B.value f s t ∂B.μ := by
  rw [term, ite_eq_left hs, eCoeff, descentE, ite_eq_left B.complementary, X,
    Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

lemma weighted_zero (h : B.Compatible.{u,v,k,r,i,e,y,x} f) :
    ∑ s ∈ P.upper, (P.G s).weight P.M * B.term f s = 0 := by
  let a := fun s => (P.G s).weight P.M * B.term f s
  change ∑ s ∈ P.upper, a s = 0
  refine Eq.trans (sum_subset B.subset ?_).symm ?_
  · intro s _ hs
    simp only [a, term, ite_eq_right hs, mul_zero]
  apply cancel_average (I := B.Z)
  calc
    _ = ∑ z : B.Z, ∑ s ∈ B.active, a (z.val * s) :=
      sum_congr rfl fun z _ => (B.translate_sum a z).symm
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun s hs => ?_
      have he (z : B.Z) := B.weight_eq f _ (B.period z s hs)
      simp only [a, he, h.1 _ s hs, ← mul_sum, B.sum_integral f h s hs, mul_zero]

end EllipticBlock

theorem nonrelevantDescent : NonrelevantDescentStatement.{u,v,w,k,r,i,e,y,x} := by
  constructor
  · intro Z _ _ A σ
    exact ⟨A.sum_dual σ, A.sum_translated σ⟩
  intro W _ _ T _ Ω _ _ R P f E _ _ _
  refine ⟨fun B h => ⟨B.sum_value f h.2.2, B.weighted_zero f h⟩, ?_⟩
  intro ι q b hb hd
  unfold NonrelevantTests.induced
  calc
    _ = ∑ s ∈ P.upper, ∑ a ∈ q, (P.G s).weight P.M * (b a).term f s := by
      refine sum_congr rfl fun s hs => ?_
      rw [hd s hs, mul_sum]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun a ha => (b a).weighted_zero f (hb a ha)

end Langlands.Stabilization.Local.WeightedCharacters
