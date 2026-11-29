import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakCasselmanCoefficient
import Langlands.Representation.Aubert.ActualCutComplex
import Langlands.Representation.Smooth.MultiplicityFreePairing

/-! # Diagonalization of a stable pairing on weak Jacquet modules -/

noncomputable section

open scoped NNReal TensorProduct

namespace Langlands.Jacquet.StablePairingData

open HarishChandraSchwartz
open Langlands.Aubert.FiniteProduct (representation)

universe uG uA uV uI uW

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (D : StablePairingData G) (ρ : Representation ℂ G V) (δ : D.M →* ℝ≥0ˣ)
  [NonarchimedeanGroup D.M] [WeaklyLocallyCompactSpace D.M]
  {A : Type uA} [CommGroup A] (j : A →* D.M) (hj : ∀ a, j a ∈ Subgroup.center D.M)
  {ι : Type uI} [Fintype ι] {W : ι → Type uW} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (τ : ∀ s, Representation ℂ D.M (W s))

set_option hygiene false in
local notation "Jord" => normalizedActionOfModulus ρ D.Nbar D.M D.hMNbar δ
set_option hygiene false in
local notation "Jopp" => D.oppositeNormalizedAction ρ δ

/-- Given the two weak Jacquet decompositions, the stable coefficient on a pure tensor is a
sum of lower coefficients multiplied by one scalar per irreducible summand. -/
def WeakJacquetPairingDiagonalStatement : Prop :=
  (∀ K : OpenSubgroup D.M, ∃ L : OpenSubgroup D.M, IsCompact (L : Set D.M) ∧ L ≤ K) →
  (∀ s, IsAdmissible (τ s)) → (∀ s, (τ s).IsIrreducible) →
  (∀ s t, s ≠ t → IsEmpty ((τ s).Equiv (τ t))) →
  ∀ (hr : IsAdmissible Jord) (hl : IsAdmissible Jopp) (hρ : IsSmooth ρ),
    D.Admits ρ hρ →
    ∀ (b : Coinvariants (smoothContragredient ρ) D.N →ₗ[ℂ] Coinvariants ρ D.Nbar →ₗ[ℂ] ℂ),
      D.IsStablePairing ρ hρ b →
      ∀ (e : (unitaryWeightPart j hj Jord).toRepresentation.Equiv (representation τ))
        (eDual : (unitaryWeightPart j hj Jopp).toRepresentation.Equiv
          (representation (fun s => smoothContragredient (τ s)))),
        ∃ c : ι → ℂ, ∀ (v : V) (ℓ : SmoothDual ρ) (m : D.M),
          D.unitaryCoefficientTensorConstantTerm (ρ := ρ) δ j hj hr hl b (v ⊗ₜ[ℂ] ℓ) m =
            ∑ s, c s *
              (eDual (unitaryWeightProjection j hj Jopp hl (Jacquet.mk _ D.N ℓ)) s).val
                (τ s m (e (unitaryWeightProjection j hj Jord hr (Jacquet.mk ρ D.Nbar v)) s))

/-- Transport the restricted stable pairing to the two products, apply Schur's lemma there,
and act by the Levi element on the ordinary Jacquet vector. -/
theorem weakJacquetPairingDiagonal : WeakJacquetPairingDiagonalStatement D ρ δ j hj τ := by
  intro hcofinal hτ hirr hne hr hl hρ hAd b hb e eDual
  let includeOrd : ((s : ι) → W s) →ₗ[ℂ] Coinvariants ρ D.Nbar :=
    (unitaryWeightPart j hj Jord).toSubmodule.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap
  let includeOpp : ((s : ι) → SmoothDual (τ s)) →ₗ[ℂ] Coinvariants (smoothContragredient ρ) D.N :=
    (unitaryWeightPart j hj Jopp).toSubmodule.subtype ∘ₗ eDual.symm.toLinearEquiv.toLinearMap
  let B := (b.flip ∘ₗ includeOrd).compl₂ includeOpp
  have hB (m : D.M) (x : ∀ s, W s) (y : ∀ s, SmoothDual (τ s)) :
      B (fun s => τ s m (x s)) (fun s => smoothContragredient (τ s) m (y s)) = B x y := by
    change b ((eDual.symm (representation (fun s => smoothContragredient (τ s)) m y) :
        unitaryWeightPart j hj Jopp) : Coinvariants (smoothContragredient ρ) D.N)
      ((e.symm (representation τ m x) : unitaryWeightPart j hj Jord) : Coinvariants ρ D.Nbar) =
        b (eDual.symm y : Coinvariants (smoothContragredient ρ) D.N)
          (e.symm x : Coinvariants ρ D.Nbar)
    have hx := e.symm.toIntertwiningMap.isIntertwining _ _ m x
    have hy := eDual.symm.toIntertwiningMap.isIntertwining _ _ m y
    change e.symm (representation τ m x) =
      (unitaryWeightPart j hj Jord).toRepresentation m (e.symm x) at hx
    change eDual.symm (representation (fun s => smoothContragredient (τ s)) m y) =
      (unitaryWeightPart j hj Jopp).toRepresentation m (eDual.symm y) at hy
    rw [hx, hy]
    exact hb.map_normalizedAction δ hAd m _ _
  obtain ⟨c, hc⟩ := multiplicityFreeInvariantPairing τ hcofinal hτ hirr hne B hB
  refine ⟨c, fun v ℓ m => ?_⟩
  let x := unitaryWeightProjection j hj Jord hr (Jacquet.mk ρ D.Nbar v)
  let y := unitaryWeightProjection j hj Jopp hl (Jacquet.mk (smoothContragredient ρ) D.N ℓ)
  let x' := (unitaryWeightPart j hj Jord).toRepresentation m x
  have hx := e.toIntertwiningMap.isIntertwining _ _ m x
  change e x' = representation τ m (e x) at hx
  calc
    _ = b (y : Coinvariants (smoothContragredient ρ) D.N) (x' : Coinvariants ρ D.Nbar) := rfl
    _ = B (e x') (eDual y) := by
      change _ = b (eDual.symm (eDual y) : Coinvariants (smoothContragredient ρ) D.N)
        (e.symm (e x') : Coinvariants ρ D.Nbar)
      rw [eDual.symm_apply_apply, e.symm_apply_apply]
    _ = _ := by
      rw [hc, hx]
      rfl

end Langlands.Jacquet.StablePairingData
