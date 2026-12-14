import Langlands.Shimura.Unitary.HarrisClozelSplitOccurrence
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.FiniteProperties

/-! # Local occurrence in exchange coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.TraceFormula.RestrictedTensor

namespace Langlands.Shimura.HarrisClozel

universe uA uG uH uE uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  (e : H ≃ₜ* (Fin 2 → G)) {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The external square in the two coordinates of `e`. -/
def exchangeRep (ρ : Representation ℂ G V) :
    Representation ℂ H (PiTensorProduct ℂ (fun _ : Fin 2 => V)) :=
  (FiniteTensor.external (fun _ : Fin 2 => ρ)).comp e.toMulEquiv.toMonoidHom

variable {ρ : Representation ℂ G V}

theorem isAdmissible_exchangeRep (hρ : IsAdmissible ρ) : IsAdmissible (exchangeRep e ρ) :=
  UnitaryOccurrence.isAdmissible_comp e
    (FiniteTensor.isAdmissible_external (fun _ : Fin 2 => ρ) fun _ => hρ)

theorem isIrreducible_exchangeRep (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible) :
    (exchangeRep e ρ).IsIrreducible := by
  let _ := hi
  exact UnitaryOccurrence.isIrreducible_comp e.toMulEquiv
    (FiniteTensor.isIrreducible_external (fun _ : Fin 2 => ρ) fun _ f =>
      (admissibleSchur_scalarEndomorphism ρ hρ hi f).exists)

/-- Inclusion of the first factor in exchange coordinates. -/
def exchangeFirst : G →* H :=
  e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin 2 => G) 0)

@[simp] theorem apply_exchangeFirst (g : G) :
    e (exchangeFirst e g) = Pi.mulSingle 0 g :=
  e.apply_symm_apply _

variable (θ : H ≃ₜ* H) (he : ∀ x i, e (θ x) i = e x (finRotate 2 i))

include he in
/-- The permutation used in the twisted character of the external square
intertwines the local action with its twist. -/
theorem exchangeRep_intertwine (ρ : Representation ℂ G V) (x : H)
    (y : PiTensorProduct ℂ (fun _ : Fin 2 => V)) :
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm
    S (exchangeRep e ρ x y) = exchangeRep e ρ (θ x) (S y) := by
  dsimp only
  change PiTensorProduct.reindex ℂ _ _ (FiniteTensor.external (fun _ : Fin 2 => ρ) (e x) y) =
    FiniteTensor.external (fun _ : Fin 2 => ρ) (e (θ x)) _
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, FiniteTensor.external_tprod, PiTensorProduct.reindex_tprod,
      Equiv.symm_symm, he]
  | add y z hy hz => simp only [map_add, hy, hz]

include he in
theorem exchangeFirst_mul_twist (x : H) :
    exchangeFirst e (e x 0) * θ (exchangeFirst e (e x 1)) = x := by
  apply e.injective
  funext i
  rw [map_mul, Pi.mul_apply, he, apply_exchangeFirst, apply_exchangeFirst]
  fin_cases i <;> simp [show finRotate 2 0 = 1 by decide, show finRotate 2 1 = 0 by decide]

include he in
theorem twist_exchangeFirst_comm (g h : G) :
    θ (exchangeFirst e h) * exchangeFirst e g = exchangeFirst e g * θ (exchangeFirst e h) := by
  apply e.injective
  funext i
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, he, apply_exchangeFirst, apply_exchangeFirst]
  fin_cases i <;> simp [show finRotate 2 0 = 1 by decide, show finRotate 2 1 = 0 by decide]

variable {A : Type uA} [Group A]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : A →* (E →L[ℂ] E))

omit [TopologicalSpace G] in
/-- A surjective intertwiner transports separation of operators by occurrences. -/
theorem occurrencesSeparate_of_surjective (ι κ : G →* A) (hs : OccurrencesSeparate π ι ρ)
    (T : E →L[ℂ] E) (ht : Function.Surjective T)
    (hT : ∀ g y, T (π (ι g) y) = π (κ g) (T y)) : OccurrencesSeparate π κ ρ := by
  intro B B' h
  have hb : B ∘L T = B' ∘L T := by
    apply hs
    intro J hJ v
    exact h (T.toLinearMap.comp J) (fun g y => by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ g y, hT]) v
  ext y
  obtain ⟨x, rfl⟩ := ht y
  exact DFunLike.congr_fun hb x

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [CompleteSpace E]
  (μ : Measure G) [μ.IsHaarMeasure]

include he μ in
/-- A first-factor occurrence and separation suffice for the external square
when the ambient action carries a surjective intertwiner for the exchange. -/
theorem exists_exchangeOccurrence (i : H →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => π (i (exchangeFirst e g)) x)
    (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hs : OccurrencesSeparate π (i.comp (exchangeFirst e)) ρ)
    (J : V →ₗ[ℂ] E) (hJ : IsOccurrence π (i.comp (exchangeFirst e)) ρ J) (hJ₀ : J ≠ 0)
    (T : E →L[ℂ] E) (ht : Function.Surjective T)
    (hT : ∀ x y, T (π (i x) y) = π (i (θ x)) (T y)) :
    ∃ L : PiTensorProduct ℂ (fun _ : Fin 2 => V) →ₗ[ℂ] E,
      L ≠ 0 ∧ IsOccurrence π i (exchangeRep e ρ) L := by
  let κ := i.comp (θ.toMulEquiv.toMonoidHom.comp (exchangeFirst e))
  have hs' := occurrencesSeparate_of_surjective π _ κ hs T ht (fun g => hT (exchangeFirst e g))
  obtain ⟨L, hL, h⟩ := exists_splitOccurrence μ π _ hn hc hρ hs hi J hJ hJ₀ κ hs' (by
    intro g k
    exact (map_mul i _ _).symm.trans
      ((congrArg i (twist_exchangeFirst_comm e θ he g k)).trans (map_mul i _ _)))
  refine ⟨L, hL, fun x y => ?_⟩
  have hx : i (exchangeFirst e (e x 0)) * κ (e x 1) = i x :=
    (map_mul i _ _).symm.trans (congrArg i (exchangeFirst_mul_twist e θ he x))
  exact (h (e x) y).trans (congrArg (fun a => π a (L y)) hx)

end Langlands.Shimura.HarrisClozel
