import Langlands.Ngo.Nonstandard.WeylMonodromy
import Langlands.Ngo.Nonstandard.DenominatorProof

/-! # Transport of paired Weyl monodromy on rational characters -/

set_option autoImplicit false

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private lemma weightSquare_mul {A B : BasedDatum} {ψ : Isogeny A B}
    {s u : A.datum.Aut} {t v : B.datum.Aut}
    (h : CompatibleSquare ψ ψ s.weightEquiv.toLinearMap t.weightEquiv.toLinearMap)
    (k : CompatibleSquare ψ ψ u.weightEquiv.toLinearMap v.weightEquiv.toLinearMap) :
    CompatibleSquare ψ ψ (s * u).weightEquiv.toLinearMap (t * v).weightEquiv.toLinearMap := by
  intro x
  change (s.weightEquiv.toLinearMap.comp u.weightEquiv.toLinearMap).baseChange ℚ (ψ.pull x) =
    ψ.pull ((t.weightEquiv.toLinearMap.comp v.weightEquiv.toLinearMap).baseChange ℚ x)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, k, h]

/-- The Weyl comparison respects conjugation and extends uniquely with fixed coordinates
on the acting group, preserving the rational character comparison. -/
theorem weylMonodromy {A B : BasedDatum} (ψ : Isogeny A B)
    {D : Type*} [Group D] (a : D →* A.datum.Aut) (b : D →* B.datum.Aut)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) : WeylMonodromyStatement ψ a b e := by
  intro hab he
  have hd (d : D) : CompatibleSquare ψ ψ (a d).weightEquiv.toLinearMap
      (b d).weightEquiv.toLinearMap := (hab d).2.2.1
  have hw (w : A.datum.weylGroup) : CompatibleSquare ψ ψ w.val.weightEquiv.toLinearMap
      (e w).val.weightEquiv.toLinearMap := he w
  have equivariant (d : D) : (weylAction a d).trans e = e.trans (weylAction b d) := by
    apply MulEquiv.ext
    intro w
    have hc : CompatibleSquare ψ ψ (weylAction a d w).val.weightEquiv.toLinearMap
        (weylAction b d (e w)).val.weightEquiv.toLinearMap := by
      rw [weylAction_val, weylAction_val, ← map_inv, ← map_inv]
      exact weightSquare_mul (weightSquare_mul (hd d) (hw w)) (hd d⁻¹)
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective B.datum
    apply LinearEquiv.ext
    intro y
    apply characterRatMap_injective B
    apply ψ.pull.injective
    exact (hw (weylAction a d w) (ratMap B.X y)).symm.trans (hc (ratMap B.X y))
  refine ⟨equivariant, SemidirectProduct.congr e (MulEquiv.refl D) equivariant, ?_, ?_⟩
  · intro x
    refine ⟨rfl, rfl, ?_⟩
    rw [weylLift_apply, weylLift_apply]
    exact weightSquare_mul (hw x.left) (hd x.right)
  · intro E hE
    exact MulEquiv.ext fun x => SemidirectProduct.ext (hE x).1 (hE x).2.1

end Langlands.Ngo.Nonstandard
