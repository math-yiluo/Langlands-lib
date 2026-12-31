import Langlands.Endoscopy.CoTempered.RectangleQuotients
import Langlands.Endoscopy.CoTempered.MixedWhittakerRows

/-! # Descent of the Whittaker normalization along spanning quotients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Whittaker Langlands.LocalFactor CommonClosure
universe u v
set_option maxHeartbeats 1800000

namespace SpanningQuotient
variable {G : Type u} [Group G] [TopologicalSpace G] {I B C : SmoothRep.{0,u,v} ℂ G}

theorem transfer (h : SpanningQuotient I B) (e : C.representation.Equiv B.representation) :
    SpanningQuotient I C := by
  obtain ⟨q,hq,hs⟩ := h
  refine ⟨e.symm.toIntertwiningMap.comp q, e.symm.surjective.comp hq, fun f => ?_⟩
  obtain ⟨c,hc⟩ := hs (e.toIntertwiningMap.comp f)
  refine ⟨c, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx : e.toLinearEquiv (f x) = c • q x := DFunLike.congr_fun hc x
  change f x = c • e.symm (q x)
  apply e.injective
  rw [hx, map_smul]
  exact congrArg (fun y => c • y) (e.toLinearEquiv.apply_symm_apply (q x)).symm

/-- One surjection respecting the two actions suffices to compare them on every map. -/
theorem all_maps (h : SpanningQuotient I B) (S : I ≃ₗ[ℂ] I) (A : B ≃ₗ[ℂ] B)
    (q : I.representation.IntertwiningMap B.representation) (hq : Function.Surjective q)
    (hs : ∀ x, q (S x) = A (q x)) :
    ∀ f : I.representation.IntertwiningMap B.representation, ∀ x, f (S x) = A (f x) := by
  obtain ⟨r,_,hr⟩ := h
  obtain ⟨c,hc⟩ := hr q
  by_cases hz : c = 0
  · rw [hz, zero_smul] at hc
    have hy : ∀ y : B, y = 0 := by
      intro y
      obtain ⟨x,rfl⟩ := hq y
      rw [hc]
      rfl
    intro f x
    exact (hy _).trans (hy _).symm
  have ht : ∀ x, r (S x) = A (r x) := by
    intro x
    apply smul_right_injective B hz
    change c • r (S x) = c • A (r x)
    rw [← map_smul A]
    rw [hc] at hs
    exact hs x
  intro f x
  obtain ⟨d,rfl⟩ := hr f
  change d • r (S x) = A (d • r x)
  rw [ht, map_smul]

end SpanningQuotient

namespace ArthurNormalized
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {n : ℕ} {I B W : MixedSign.Space.{u,max u v} F E n}
    {A : W ≃ₗ[ℂ] W} (a : ArthurNormalized.{u,v} σ hσ ψ W A)

include a in
/-- The scalar on the standard module is determined before passing to its head. -/
theorem quotient_action (hn : 0 < n) {M : (fieldData F E).Multisegment.{max u v,u}}
    (hW : M.IsLanglandsHead W) (hB : OrderedModel M B) :
    letI := (fieldData F E).topology
    SpanningQuotient I B → ∀ (S : I ≃ₗ[ℂ] I),
    (∀ g x, S (I.representation g x) = I.representation (glTwist σ n hσ g) (S x)) →
    (∀ ℓ : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
      I.representation, ∀ x, ℓ.val (S x) = ℓ.val x) →
    ∃ q : I.representation.IntertwiningMap W.representation, Function.Surjective q ∧
      ∀ x, q (S x) = A (q x) := by
  let := (fieldData F E).topology
  intro hI S hS hfix
  obtain ⟨e⟩ := a.orderedEquiv hn hW hB
  obtain ⟨p,hp,hspan⟩ := hI.transfer e
  let f : I.representation.IntertwiningMap a.model.representation :=
    { toLinearMap := a.op.op.symm.toLinearMap.comp (p.toLinearMap.comp S.toLinearMap)
      isIntertwining' := fun g => LinearMap.ext fun x => by
        change a.op.op.symm (p (S (I.representation g x))) =
          a.model.representation g (a.op.op.symm (p (S x)))
        apply a.op.op.injective
        rw [LinearEquiv.apply_symm_apply, hS, p.isIntertwining, a.op.intertwine,
          LinearEquiv.apply_symm_apply] }
  obtain ⟨c,hc⟩ := hspan f
  have he (x : I) : p (S x) = c • a.op.op (p x) := by
    have hx : a.op.op.symm (p (S x)) = c • p x := DFunLike.congr_fun hc x
    rw [← map_smul, ← hx, LinearEquiv.apply_symm_apply]
  have hone : c = 1 := by
    by_contra hne
    apply a.op.nonzero
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hp y
    have h : a.functional.val (p (S x)) = a.functional.val (p x) :=
      hfix (functionalsComap p a.functional) x
    rw [he, map_smul, a.op.normalized, smul_eq_mul] at h
    change a.functional.val (p x) = 0
    exact (mul_eq_zero.mp (show (c - 1) * a.functional.val (p x) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨a.proj.comp p, a.standard.2.1.comp hp, fun x => ?_⟩
  change a.proj (p (S x)) = A (a.proj (p x))
  rw [he, hone, one_smul, a.induces]

end ArthurNormalized
end Langlands.Endoscopy.CoTempered.MixedOperators
