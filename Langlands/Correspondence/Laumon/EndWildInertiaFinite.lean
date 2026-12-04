import Langlands.Correspondence.Laumon.EndWildInertiaPGroup
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.WildImageFiniteProof
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-order wild action at a henselian end

Restrict a continuous finite-model representation of the henselian end to the Galois group
of its completion. Wild inertia of the end is covered by wild inertia of the completion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Ramification.Local (localWildInertia absoluteFiniteRestriction)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "K" => LaurentSeries k
local notation "Ω" => SeparableClosure (LaurentSeries k)

set_option maxHeartbeats 150000 in
private theorem isOfFinOrder_representation_of_mem_completedWildInertia
    (B : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(Ω/K))
    (hB : IsLadicContinuous ℓ B) (hBdef : IsLadicDefinedOverFiniteExtension ℓ B)
    {τ : Gal(Ω/K)} (hτ : τ ∈ localWildInertia K Ω) :
    IsOfFinOrder (B.representation τ) := by
  obtain ⟨D, hD⟩ := (wildImageFinite.{u, u, u, u + 1} K Ω ℓ
    (natCast_ne_zero_laurentSeries_residueField k ℓ) Gal(Ω/K) (MonoidHom.id _)
    Topology.IsEmbedding.id (fun x _ => ⟨x, rfl⟩) B hB hBdef).1
  let r := (absoluteFiniteRestriction K Ω D).toMonoidHom
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (r τ)).exists_pow_eq_one
  have hr : r (τ ^ n) = 1 := (map_pow r τ n).trans hpow
  have he : B.representation (τ ^ n) = 1 := hD (τ ^ n) (pow_mem hτ n) hr
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (map_pow B.representation τ n).symm.trans he⟩

set_option maxHeartbeats 100000 in
/-- Wild operators of the restriction to the completion have finite order. -/
private theorem isOfFinOrder_restrict_completion
    (A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k))
    (hA : IsLadicContinuous ℓ A) (hdef : IsLadicDefinedOverFiniteExtension ℓ A)
    {τ : Gal(Ω/K)} (hτ : τ ∈ localWildInertia K Ω) :
    IsOfFinOrder ((A.restrict (completionRestriction k)).representation τ) :=
  isOfFinOrder_representation_of_mem_completedWildInertia k ℓ
    (A.restrict (completionRestriction k))
    (isLadicContinuous_restrict ℓ (completionRestriction k)
      (henselianCompletionGalois k).continuous hA)
    (isLadicDefinedOverFiniteExtension_restrict ℓ (completionRestriction k) hdef) hτ

set_option maxHeartbeats 100000 in
/-- The same statement, read on the original representation. -/
private theorem isOfFinOrder_completionRestriction
    (A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k))
    (hA : IsLadicContinuous ℓ A) (hdef : IsLadicDefinedOverFiniteExtension ℓ A)
    {τ : Gal(Ω/K)} (hτ : τ ∈ localWildInertia K Ω) :
    IsOfFinOrder (A.representation (completionRestriction k τ)) :=
  isOfFinOrder_restrict_completion k ℓ A hA hdef hτ

set_option maxHeartbeats 100000 in
/-- Every wild operator in a continuous finite-model representation of an end field has
finite order. -/
theorem isOfFinOrder_representation_of_mem_endWildInertia
    (A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k))
    (hA : IsLadicContinuous ℓ A) (hdef : IsLadicDefinedOverFiniteExtension ℓ A)
    {σ : Gal(endGenericClosure k/endField k)} (hσ : σ ∈ endWildInertia k) :
    IsOfFinOrder (A.representation σ) :=
  (mem_map_localWildInertia_of_mem_endWildInertia k hσ).elim fun _ hτ =>
    hτ.2 ▸ isOfFinOrder_completionRestriction k ℓ A hA hdef hτ.1

set_option maxHeartbeats 100000 in
/-- A stalk admitting a continuous finite model has only finite-order wild operators. -/
theorem isOfFinOrder_of_isContinuousFiniteModelStalk
    {M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    {ρ : Gal(endGenericClosure k/endField k) → (M ⟶ M)}
    (hM : IsContinuousFiniteModelStalk ℓ M ρ)
    {σ : Gal(endGenericClosure k/endField k)} (hσ : σ ∈ endWildInertia k) :
    IsOfFinOrder (ρ σ).hom := by
  obtain ⟨A, hA, hdef, e, -, h⟩ := hM
  obtain ⟨n, hn, ha⟩ :=
    (isOfFinOrder_representation_of_mem_endWildInertia k ℓ A hA hdef hσ).exists_pow_eq_one
  have hs : Function.Semiconj e (A.representation σ) (ρ σ).hom := h σ
  have hv (v : A) : (A.representation σ)^[n] v = v :=
    (Module.End.pow_apply _ n v).symm.trans (LinearMap.congr_fun ha v)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, LinearMap.ext fun x => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective x
  exact (Module.End.pow_apply _ n (e v)).trans ((hs.iterate_right n v).symm.trans
    (congrArg e (hv v)))

end Langlands.Henniart.Laumon
