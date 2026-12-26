import Langlands.Endoscopy.Rigid.Global.GlobalVanishingStatement
import Langlands.Endoscopy.Rigid.Global.FiniteFactorization

/-! # Reduction of global vanishing to the finite levels

A map from the absolute Galois group to the global rigid band is principal as soon as its
projections to cofinally many finite levels are principal. The witnesses at the finite levels are
assembled by compactness of the band.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}

/-- If cofinally many finite-level projections of `c` are principal, then `c` is principal. -/
theorem exists_principal_of_forall_level
    (c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F))
    (hc : ∀ i : Index F, ∃ j, i ≤ j ∧ ∃ r : LevelPoints ι j (AlgebraicClosure F),
      ∀ σ, proj ι j _ (c σ) = r⁻¹ * σ • r) :
    ∃ p : P ι (AlgebraicClosure F), ∀ σ, c σ = p⁻¹ * σ • p := by
  classical
  let X (i : Index F) : Set (P ι (AlgebraicClosure F)) :=
    proj ι i _ ⁻¹' {r | ∀ σ, proj ι i _ (c σ) = r⁻¹ * σ • r}
  have closed (i : Index F) : IsClosed (X i) :=
    (isClosed_discrete _).preimage (proj ι i _).continuous
  have mono {i j : Index F} (h : i ≤ j) : X j ⊆ X i := by
    intro p hp σ
    rw [← proj_transition h, ← proj_transition h p, hp σ, map_mul, map_inv,
      LevelPoints.transition_smul]
  have directed : Directed (· ⊇ ·) X := fun i j => by
    obtain ⟨k, hi, hj⟩ := Index.common i j
    exact ⟨k, mono hi, mono hj⟩
  have nonempty (i : Index F) : (X i).Nonempty := by
    obtain ⟨j, hij, r, hr⟩ := hc i
    obtain ⟨p, hp⟩ := proj_surjective ι j r
    refine ⟨p, mono hij ?_⟩
    change ∀ σ, proj ι j _ (c σ) = (proj ι j _ p)⁻¹ * σ • proj ι j _ p
    rw [hp]
    exact hr
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    X directed nonempty (fun i => (closed i).isCompact) closed
  have hp' := Set.mem_iInter.mp hp
  exact ⟨p, fun σ => Subtype.ext (funext fun i => hp' i σ)⟩

/-- Global vanishing follows from vanishing at cofinally many finite levels. -/
theorem globalBandH1Vanishes_of_forall_level
    (H : ∀ c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F), Continuous c →
      (∀ σ τ, c (σ * τ) = c σ * σ • c τ) → ∀ i : Index F, ∃ j, i ≤ j ∧
        ∃ r : LevelPoints ι j (AlgebraicClosure F), ∀ σ, proj ι j _ (c σ) = r⁻¹ * σ • r) :
    GlobalBandH1Vanishes ι :=
  fun c hc hcoc => exists_principal_of_forall_level c (H c hc hcoc)

end Langlands.Endoscopy.Rigid.Global
