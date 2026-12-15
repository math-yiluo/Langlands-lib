import Langlands.Endoscopy.Parameter.CrossProduct
import Langlands.Endoscopy.Parameter.PairOverlap

/-! # Continued values for the ratio of three signed products -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Filter _root_.Topology LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}
    (s : QuadraticWeilLift F E) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {d : Fin t → ℕ} (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    (e : Fin m ⊕ Fin n ≃ Fin t)

/-- The cross terms with the sign of the extra pairs from combining the two parts. -/
def signedCrossProduct (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (s.pairOverlap Y e).card * s.crossProduct.{u,v} ψ μ Y e z

theorem signedProduct_split {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) (z : ℂ) :
    s.signedProduct.{u,v} ψ μ Y z =
      s.signedProduct.{u,v} ψ μ (d := fun i => d (e (.inl i))) (fun i => Y (e (.inl i))) z *
      s.signedProduct.{u,v} ψ μ (d := fun i => d (e (.inr i))) (fun i => Y (e (.inr i))) z *
      s.signedCrossProduct.{u,v} ψ μ Y e z := by
  unfold signedProduct signedCrossProduct
  rw [s.classProduct_split ψ μ Y e, s.infinitesimalPairs_split Y e hp, pow_add, pow_add]
  ac_rfl

theorem betaExponent_split {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    s.betaExponent.{u,v} Y =
      s.betaExponent.{u,v} (d := fun i => d (e (.inl i))) (fun i => Y (e (.inl i))) +
      s.betaExponent.{u,v} (d := fun i => d (e (.inr i))) (fun i => Y (e (.inr i))) +
      ((s.pairOverlap Y e).card + s.crossSum.{u,v} Y e) := by
  unfold betaExponent
  rw [s.classSum_split Y e, s.infinitesimalPairs_split Y e hp, Nat.cast_add, Nat.cast_add]
  ac_rfl

theorem signedCrossProduct_order {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    ExtendsAtZero (s.signedCrossProduct.{u,v} ψ μ Y e)
      ((-1 : ℂ) ^ ((s.pairOverlap Y e).card + s.crossSum.{u,v} Y e)) := by
  obtain ⟨g,hg,v,eg⟩ := s.crossProduct_order.{u,v} ψ μ Y e hp
  refine ⟨fun z => (-1 : ℂ) ^ (s.pairOverlap Y e).card * g z, analyticAt_const.mul hg, ?_, ?_⟩
  · dsimp only
    rw [v, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  filter_upwards [eg] with z hz
  rw [signedCrossProduct, hz]

/-- The analytic step of the comparison formula. The three supplied values may be
identified with representation-theoretic scalars by separate comparison results. -/
theorem signedCrossProduct_ratio {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a)
    {β βp βm : ℂ} (h : ExtendsAtZero (s.signedProduct.{u,v} ψ μ Y) β)
    (hl : ExtendsAtZero (s.signedProduct.{u,v} ψ μ (d := fun i => d (e (.inl i)))
      (fun i => Y (e (.inl i)))) βp)
    (hr : ExtendsAtZero (s.signedProduct.{u,v} ψ μ (d := fun i => d (e (.inr i)))
      (fun i => Y (e (.inr i)))) βm) :
    ExtendsAtZero (s.signedCrossProduct.{u,v} ψ μ Y e) (β / (βp * βm)) := by
  rw [h.unique (s.signedProduct_order ψ μ Y hp),
    hl.unique (s.signedProduct_order ψ μ _ (fun i => hp (e (.inl i)))),
    hr.unique (s.signedProduct_order ψ μ _ (fun i => hp (e (.inr i)))),
    s.betaExponent_split Y e hp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_div_cancel_left₀ _ (mul_ne_zero
      (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))]
  exact s.signedCrossProduct_order ψ μ Y e hp

theorem crossSum_tempered (ht : ∀ i, TemperedAClass (Y i)) : s.crossSum.{u,v} Y e = 0 := by
  unfold TemperedAClass at ht
  choose X hX hx using ht
  rw [← funext hX]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    s.pairExponent_tempered _ _ (hx (e (.inl i))) (hx (e (.inr j)))

theorem signedCrossProduct_tempered {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a)
    (ht : ∀ i, TemperedAClass (Y i)) :
    ExtendsAtZero (s.signedCrossProduct.{u,v} ψ μ Y e) ((-1 : ℂ) ^ (s.pairOverlap Y e).card) := by
  simpa only [s.crossSum_tempered.{u,v} Y e ht, add_zero, zpow_natCast] using
    s.signedCrossProduct_order.{u,v} ψ μ Y e hp

end Langlands.Endoscopy.Parameter.QuadraticWeilLift
