import Langlands.Algebra.UnramifiedEmbeddingEvaluation
import Mathlib.RingTheory.TotallySplit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Evaluation and lifting over a splitting domain -/

set_option autoImplicit false
noncomputable section

universe u v w z
open scoped TensorProduct

namespace Langlands.Algebra.SeparableTensor

variable {R : Type u} {B : Type v} {S : Type w} {E : Type z}
    [CommRing R] [CommRing B] [CommRing S] [CommRing E]
    [Algebra R B] [Algebra R S] [Algebra R E] [IsDomain S]

variable (R B S) in
/-- Maps from a finite algebra to a domain are finite in number. -/
theorem finite_maps_to_domain [Module.Finite R B] : Finite (B →ₐ[R] S) := by
  let j := IsScalarTower.toAlgHom R S (FractionRing S)
  apply Finite.of_injective (fun φ : B →ₐ[R] S => j.comp φ)
  intro φ ψ h
  exact AlgHom.ext fun x => IsFractionRing.injective S (FractionRing S)
    (DFunLike.congr_fun h x)

/-- A splitting supplies enough distinct algebra maps for the rank criterion. -/
theorem finrank_le_card_maps_of_split [Module.Free R B] [Module.Finite R B]
    (h : Algebra.IsFiniteSplit S (S ⊗[R] B)) : Module.finrank R B ≤ Nat.card (B →ₐ[R] S) := by
  obtain ⟨n, ⟨e⟩⟩ := h.nonempty_algEquiv_fun
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  have hn := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin] at hn
  let p (i : Fin n) := (Pi.evalAlgHom S (fun _ : Fin n => S) i).comp e.toAlgHom
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hne
    have H := DFunLike.congr_fun hij (e.symm (Pi.single j 1))
    change e (e.symm (Pi.single j 1)) i = e (e.symm (Pi.single j 1)) j at H
    rw [e.apply_symm_apply, Pi.single_eq_of_ne hne, Pi.single_eq_same] at H
    exact zero_ne_one H
  have := finite_maps_to_domain R B S
  rw [hn, ← Nat.card_fin n]
  exact Nat.card_le_card_of_injective _ ((AlgHom.liftEquiv R S B S).symm.injective.comp hp)

/-- The canonical splitting by all algebra maps, independent of the chosen splitting. -/
def splitEmbeddingEquiv [Module.Free R B] [Module.Finite R B] [Algebra.Etale R B]
    (h : Algebra.IsFiniteSplit S (S ⊗[R] B)) :
    S ⊗[R] B ≃ₐ[S] ((B →ₐ[R] S) → S) :=
  let _ := finite_maps_to_domain R B S
  unramifiedEmbeddingEquiv R B S (finrank_le_card_maps_of_split h)

/-- A map from a finite étale subalgebra extends into a flat splitting domain of the
larger algebra. -/
theorem exists_extension_of_split [Module.Flat R S] [Algebra.Etale R B]
    (f : B →ₐ[R] E) (hf : Function.Injective f)
    (h : Algebra.IsFiniteSplit S (S ⊗[R] E)) (φ : B →ₐ[R] S) :
    ∃ ψ : E →ₐ[R] S, ψ.comp f = φ := by
  obtain ⟨n, ⟨e⟩⟩ := h.nonempty_algEquiv_fun
  obtain ⟨x, hx, he⟩ := exists_evaluation_element φ
  let g := Algebra.TensorProduct.map (AlgHom.id S S) f
  have hg : Function.Injective g := Module.Flat.lTensor_preserves_injective_linearMap
    (M := S) f.toLinearMap hf
  have hn : ∃ i, e (g x) i ≠ 0 := by
    by_contra! hzero
    have h' : x = 0 := hg (e.injective (by rw [map_zero, map_zero]; exact funext hzero))
    rw [h', map_zero] at hx
    exact zero_ne_one hx
  obtain ⟨i, hi⟩ := hn
  let p := (Pi.evalAlgHom S (fun _ : Fin n => S) i).comp e.toAlgHom
  refine ⟨(AlgHom.liftEquiv R S E S).symm p, AlgHom.ext fun b => ?_⟩
  have H := congrArg (p.comp g) (he (1 ⊗ₜ[R] b))
  rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at H
  have h' := mul_left_cancel₀ (show (p.comp g) x ≠ 0 from hi) H
  change (1 : S) * φ b = p (1 ⊗ₜ[R] f b) at h'
  rw [one_mul] at h'
  exact h'.symm

/-- For an integral domain extension, faithfulness on the base suffices. -/
theorem injective_of_integral [IsDomain E] [Algebra.IsIntegral R E]
    (ψ : E →ₐ[R] S) (h : Function.Injective (algebraMap R S)) : Function.Injective ψ := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  apply (RingHom.injective_iff_ker_eq_bot ψ.toRingHom).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := R)
  ext x
  change ψ (algebraMap R E x) = 0 ↔ x = 0
  rw [ψ.commutes, map_eq_zero_iff _ h]

/-- An injective extension with the prescribed algebra structure on the target. -/
theorem exists_injective_over_of_split [Module.Flat R S] [Algebra.Etale R B]
    [IsDomain E] [Algebra.IsIntegral R E] [Algebra B E] [IsScalarTower R B E]
    (hf : Function.Injective (algebraMap B E)) (hs : Function.Injective (algebraMap R S))
    (h : Algebra.IsFiniteSplit S (S ⊗[R] E)) (φ : B →ₐ[R] S) :
    letI := φ.toRingHom.toAlgebra
    ∃ ψ : E →ₐ[B] S, Function.Injective ψ := by
  obtain ⟨ψ, hψ⟩ := exists_extension_of_split (IsScalarTower.toAlgHom R B E) hf h φ
  let := φ.toRingHom.toAlgebra
  exact ⟨{ ψ.toRingHom with commutes' := fun b => DFunLike.congr_fun hψ b },
    injective_of_integral ψ hs⟩

end Langlands.Algebra.SeparableTensor
