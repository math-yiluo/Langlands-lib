import Langlands.Covering.GenuineBorelAverageInvariance
import Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison

/-! # The unipotent transformation of iterated Whittaker averages -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic NumberField

universe u v
variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s) (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

/-- The comparison on the product cover retains the full circle coordinate. -/
theorem borelConstantTerm_whittakerTwist (φ : E → ℂ) :
    borelConstantTerm (whittakerTwistFamily U ψ hψ hψK) (whittakerTwist φ) =
      whittakerTwist (borelWhittakerCoefficient U ψ φ) := by
  unfold borelConstantTerm borelWhittakerCoefficient
  induction List.finRange r generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [show blockUnipotentAverage ((whittakerTwistFamily U ψ hψ hψK).lift
        (Nat.sub_add_cancel k.isLt.le)) (whittakerTwist φ) =
        whittakerTwist (blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ φ) from
      blockUnipotentAverage_whittakerTwist ψ _ φ]
    exact ih _

include hψ hψK in
/-- The transformation law only uses rational invariance of the input function. -/
theorem borelWhittakerCoefficient_lift_mul (l : upperUnipotent r (Adeles K) →* E)
    (hl : IsCompatibleBorelLift U l) (φ : E → ℂ)
    (hφ : ∀ (q : upperUnipotent r K) (g : E), φ (l (rationalUpperUnipotent q) * g) = φ g)
    (x : upperUnipotent r (Adeles K)) (g : E) :
    borelWhittakerCoefficient U ψ φ (l x * g) =
      (borelSimpleRootCharacter ψ x : ℂ) * borelWhittakerCoefficient U ψ φ g := by
  let U' := whittakerTwistFamily U ψ hψ hψK
  let l' : upperUnipotent r (Adeles K) →* E × Circle := l.prod (borelSimpleRootCharacter ψ)
  have hl' : IsCompatibleBorelLift U' l' := fun h X => by
    refine Prod.ext (hl h X) ?_
    change ψ (simpleRootEntrySum (blockUnipotent h (Multiplicative.toAdd X) :
      Matrix (Fin r) (Fin r) (Adeles K))) = ψ (blockSimpleRootEntry (Multiplicative.toAdd X))
    rw [simpleRootEntrySum_blockUnipotent]
  have hf (q : upperUnipotent r K) (e : E × Circle) :
      whittakerTwist φ (l' (rationalUpperUnipotent q) * e) = whittakerTwist φ e := by
    simp only [whittakerTwist, l', Prod.fst_mul, Prod.snd_mul, MonoidHom.prod_apply,
      borelSimpleRootCharacter_rational hψK q, one_mul, hφ]
  have ht := borelConstantTerm_mul_of_rational U' l' hl' (whittakerTwist φ) hf x
    (g, (borelSimpleRootCharacter ψ x)⁻¹)
  simp only [U', borelConstantTerm_whittakerTwist, whittakerTwist, l', Prod.fst_mul,
    Prod.snd_mul, MonoidHom.prod_apply, mul_inv_cancel, inv_one, Circle.coe_one, mul_one,
    inv_inv] at ht
  exact ht.trans (mul_comm _ _)

end Langlands.KazhdanPatterson
