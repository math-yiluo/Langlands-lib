import Langlands.Endoscopy.Weighted.CoefficientTransport
import Langlands.Endoscopy.Nonstandard.Out12Proof

/-! # Dependence of the fixed coroot coefficient on the rational action -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

private theorem change_action (D : BasedDatum) {Γ Δ : Type*}
    [Group Γ] [Finite Γ] [Group Δ] [Finite Δ] (u : Γ →* D.datum.Aut) (v : Δ →* D.datum.Aut)
    (hu : ∀ g, ∃ d, v d = u g) (hv : ∀ d, ∃ g, u g = v d) :
    (∀ S, invariantCoroots D u S = invariantCoroots D v S) ∧
      ∀ p, GroupGoodAt D u p ↔ GroupGoodAt D v p := by
  constructor
  · have he : (⨅ g, (u g).coweightEquiv.symm.toLinearMap.eqLocus LinearMap.id) =
        ⨅ d, (v d).coweightEquiv.symm.toLinearMap.eqLocus LinearMap.id := by
      apply le_antisymm
      · refine le_iInf fun d => ?_
        obtain ⟨g, h⟩ := hv d
        rw [← h]
        exact iInf_le _ g
      · refine le_iInf fun g => ?_
        obtain ⟨d, h⟩ := hu g
        rw [← h]
        exact iInf_le _ d
    intro S
    unfold invariantCoroots
    rw [he]
  · let f := RootPairing.Equiv.weightHom D.datum
    have he : (f.comp u).range = (f.comp v).range := by
      ext a
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨d, h⟩ := hu g
        exact ⟨d, congrArg f h⟩
      · rintro ⟨d, rfl⟩
        obtain ⟨g, h⟩ := hv d
        exact ⟨g, congrArg f h⟩
    intro p
    unfold GroupGoodAt
    rw [he]

/-- The first rational character image determines the two fixed lattices, the good primes
and, for matching Levi subsets, the coefficient. -/
theorem coefficientTransport {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ Δ : Type*} [Group Γ] [Finite Γ] [Group Δ] [Finite Δ]
    (ρ : CommonAction ψ Γ) (σ : CommonAction ψ Δ) (M : LeviPair ρ) (N : LeviPair σ) :
    CoefficientTransportStatement ρ σ M N := by
  intro he hM hN
  have lift₁ (g : Γ) : ∃ d, σ.first d = ρ.first g ∧ σ.second d = ρ.second g := by
    obtain ⟨d, hd⟩ := he.le (Set.mem_range_self g)
    exact ⟨d, (ψ.out12_faithful A B _ _ (ρ.compat g)).2 _ _ (σ.compat d) hd⟩
  have lift₂ (d : Δ) : ∃ g, ρ.first g = σ.first d ∧ ρ.second g = σ.second d := by
    obtain ⟨g, hg⟩ := he.ge (Set.mem_range_self d)
    exact ⟨g, (ψ.out12_faithful A B _ _ (σ.compat d)).2 _ _ (ρ.compat g) hg⟩
  obtain ⟨hA, hA'⟩ := change_action A ρ.first σ.first
    (fun g => (lift₁ g).imp fun _ h => h.1) (fun d => (lift₂ d).imp fun _ h => h.1)
  obtain ⟨hB, hB'⟩ := change_action B ρ.second σ.second
    (fun g => (lift₁ g).imp fun _ h => h.2) (fun d => (lift₂ d).imp fun _ h => h.2)
  refine ⟨hA, hB, ?_, ?_⟩
  · intro p hp
    unfold CommonAction.GoodAt
    rw [hA', hB']
  · simp only [CommonAction.coefficient, CommonAction.index, CommonAction.transported,
      hA, hB, hM, hN]

end Langlands.Endoscopy.Weighted
