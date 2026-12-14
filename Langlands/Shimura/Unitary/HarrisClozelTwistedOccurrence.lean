import Langlands.Shimura.Unitary.HarrisClozelExchangeOccurrence
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction

/-! # Twisted local occurrences in an irreducible unitary action -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.TraceFormula.RestrictedTensor

namespace Langlands.Shimura.HarrisClozel

universe uA uG uH uE uV

variable {A : Type uA} [Group A]
  {G : Type uG} [Group G] [TopologicalSpace G]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : A →* (E →L[ℂ] E)) (ι : G →* A) (θ : G ≃ₜ* G)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A local irreducible admissible factor of `π` equipped with an invertible
intertwiner for `θ`. The occurrence need not be preserved by a global twist. -/
def IsTwistedOccurrence (ρ : Representation ℂ G V) (S : V ≃ₗ[ℂ] V) : Prop :=
  IsAdmissible ρ ∧ ρ.IsIrreducible ∧
  (∃ J : V →ₗ[ℂ] E, J ≠ 0 ∧ IsOccurrence π ι ρ J) ∧
  ∀ g x, S (ρ g x) = ρ (θ g) (S x)

variable {H : Type uH} [Group H] [TopologicalSpace H]
  {ρ : Representation ℂ G V} {S : V ≃ₗ[ℂ] V}

/-- Change the local group by a chart respecting both the inclusion and twist. -/
theorem IsTwistedOccurrence.comp (h : IsTwistedOccurrence π ι θ ρ S)
    (e : H ≃ₜ* G) (i : H →* A) (τ : H ≃ₜ* H)
    (hi : ∀ x, ι (e x) = i x) (ht : ∀ x, e (τ x) = θ (e x)) :
    IsTwistedOccurrence π i τ (ρ.comp e.toMulEquiv.toMonoidHom) S := by
  obtain ⟨ha, hirr, ⟨J, hJ, hj⟩, hS⟩ := h
  refine ⟨UnitaryOccurrence.isAdmissible_comp e ha,
    UnitaryOccurrence.isIrreducible_comp e.toMulEquiv hirr, ⟨J, hJ, ?_⟩, ?_⟩
  · intro x y
    rw [← hi]
    exact hj (e x) y
  · intro x y
    change S (ρ (e x) y) = ρ (e (τ x)) (S y)
    rw [ht, hS]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [CompleteSpace E]
  (hπ : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
  (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
    (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
  (T : E →L[ℂ] E)

include hπ hirr in
/-- When the twist preserves the local factor, a nonzero occurrence yields an
invertible local intertwiner by isotypy. -/
theorem exists_twistedOccurrence (hc : ∀ x, Continuous fun g => π (ι g) x)
    (hs : ∀ a, ∃ y c, a = ι y * c ∧ ∀ z, ι z * c = c * ι z)
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (J : V →ₗ[ℂ] E) (hj : IsOccurrence π ι ρ J) (hJ : J ≠ 0)
    (ht : Function.Injective T) (hT : ∀ g y, T (π (ι g) y) = π (ι (θ g)) (T y)) :
    ∃ S : V ≃ₗ[ℂ] V, IsTwistedOccurrence π ι θ ρ S := by
  let σ := ρ.comp θ.symm.toMulEquiv.toMonoidHom
  let k := T.toLinearMap.comp J
  have hk : IsOccurrence π ι σ k := by
    intro g x
    change T (J (ρ (θ.symm g) x)) = π (ι g) (T (J x))
    rw [hj, hT, θ.apply_symm_apply]
  have hk₀ : k ≠ 0 := by
    intro h
    apply hJ
    ext x
    apply ht
    exact (DFunLike.congr_fun h x).trans (map_zero T).symm
  obtain ⟨S, hS⟩ := TraceFormula.IsotypicTrace.isotypic_of_occurrence π ι ρ Measure.haar
    hπ hc hs hirr ha hi J hj hJ σ (UnitaryOccurrence.isAdmissible_comp θ.symm ha).1
    (UnitaryOccurrence.isIrreducible_comp θ.symm.toMulEquiv hi) k hk hk₀
  refine ⟨S, ha, hi, ⟨J, hJ, hj⟩, fun g x => ?_⟩
  have h : S (ρ (θ.symm (θ g)) x) = ρ (θ g) (S x) := hS (θ g) x
  rwa [θ.symm_apply_apply] at h

include hπ hirr in
/-- When the twist exchanges the two coordinates, the reindexing operator on
the external square supplies the local intertwiner. -/
theorem twistedOccurrence_exchangeRep (e : H ≃ₜ* (Fin 2 → G)) (i : H →* A) (τ : H ≃ₜ* H)
    (he : ∀ x j, e (τ x) j = e x (finRotate 2 j))
    (hc : ∀ x, Continuous fun g => π (i (exchangeFirst e g)) x)
    (hs : ∀ a, ∃ y c, a = i (exchangeFirst e y) * c ∧
      ∀ z, i (exchangeFirst e z) * c = c * i (exchangeFirst e z))
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (J : V →ₗ[ℂ] E) (hj : IsOccurrence π (i.comp (exchangeFirst e)) ρ J) (hJ : J ≠ 0)
    (ht : Function.Surjective T) (hT : ∀ g y, T (π (i g) y) = π (i (τ g)) (T y)) :
    IsTwistedOccurrence π i τ (exchangeRep e ρ)
      (PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm) := by
  have hsep := occurrencesSeparate π (i.comp (exchangeFirst e)) ρ hπ hs hirr hi J hj hJ
  have hn : ∀ a x, ‖π a x‖ = ‖x‖ := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (π a)).2 (hπ a)
  exact ⟨isAdmissible_exchangeRep e ha, isIrreducible_exchangeRep e ha hi,
    exists_exchangeOccurrence e τ he π Measure.haar i hn hc ha hi hsep J hj hJ T ht hT,
    exchangeRep_intertwine e τ he ρ⟩

end Langlands.Shimura.HarrisClozel
