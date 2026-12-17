import Langlands.Global.SimilitudeDiagonalAdjoint
import Langlands.Global.SimilitudeTraceChain
import Langlands.Global.SimilitudeDivisionCovolume
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Reduction of similitude covolume comparison to one diagonal entry -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution
variable {B : Type} [Ring B] [Algebra ℚ B] {σ : AlgebraInvolution ℚ B}
    {D : Type} [DivisionRing D] [Algebra ℚ D] {θ : AlgebraInvolution ℚ D}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Adjoin one distinguished coefficient to a diagonal form. -/
def adjoinGramEntry (d : ι → Dˣ) (a : Dˣ) : Option ι → Dˣ
  | none => a
  | some i => d i

theorem IsMatrixAdjoint.reindex_diagonal {e : B ≃ₐ[ℚ] Matrix ι ι D} {d : ι → Dˣ}
    (h : IsMatrixAdjoint σ θ e (diagonalGramUnit d)) (p : ι ≃ κ) :
    IsMatrixAdjoint σ θ (e.trans (Matrix.reindexAlgEquiv ℚ D p))
      (diagonalGramUnit (d ∘ p.symm)) := by
  let f := Matrix.reindexAlgEquiv ℚ D p
  have hd : (diagonalGramUnit (d ∘ p.symm) : Matrix κ κ D) = f (diagonalGramUnit d) := by
    ext i j
    change Matrix.diagonal (fun i => (d (p.symm i):D)) i j =
      Matrix.diagonal (fun i => (d i:D)) (p.symm i) (p.symm j)
    by_cases he : i = j
    · subst j; simp
    · simp [he,p.symm.injective.ne he]
  have hs (x : Matrix ι ι D) : θ.matrixStar κ (f x) = f (θ.matrixStar ι x) := rfl
  constructor
  · rw [hd, hs, h.hermitian]
  · intro x
    change θ.matrixStar κ (f (e x)) * _ = _ * f (e (σ x))
    rw [hd, hs, ← _root_.map_mul, ← _root_.map_mul, h.adjoint]

end Langlands.Shimura.AlgebraInvolution
namespace Langlands.Global

section Comparison
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    {D : Type} [DivisionRing D] [Algebra ℚ D] {θ : AlgebraInvolution ℚ D}
    {n : ℕ} {σ τ : AlgebraInvolution ℚ B}
    {e f : B ≃ₐ[ℚ] Matrix (Fin (n+1)) (Fin (n+1)) D}
    {d d' : Fin (n+1) → Dˣ}

local notation "I" => Option (Fin n)

/-- Change one coordinate at a time. At the end only the rational change
of the matrix chart remains. -/
theorem TraceCovolumeComparison.of_diagonal_entries
    (step : ∀ (ρ : AlgebraInvolution ℚ B), ρ.IsSecondKind →
      ∀ (u : Bˣ) (hu : ρ (u:B) = u) (E : B ≃ₐ[ℚ] Matrix I I D)
        (c : Fin n → Dˣ) (a b : Dˣ),
        (∀ i, θ (c i : D) = c i) → θ (a:D) = a → θ (b:D) = b →
        IsMatrixAdjoint ρ θ E (diagonalGramUnit (adjoinGramEntry c a)) →
        IsMatrixAdjoint (ρ.hermitianTwist u hu) θ E (diagonalGramUnit (adjoinGramEntry c b)) →
        TraceCovolumeComparison ρ (ρ.hermitianTwist u hu))
    (hσ : σ.IsSecondKind) (hd : ∀ i, θ (d i : D) = d i) (hd' : ∀ i, θ (d' i : D) = d' i)
    (h : IsMatrixAdjoint σ θ e (diagonalGramUnit d))
    (h' : IsMatrixAdjoint τ θ f (diagonalGramUnit d')) : TraceCovolumeComparison σ τ := by
  suffices H : ∀ s : Finset (Fin (n+1)), (∀ i ∉ s, d i = d' i) → TraceCovolumeComparison σ τ by
    intro m m' ν ν' hm hν hν'
    exact H Finset.univ (by simp) hm hν hν'
  intro s
  induction s using Finset.induction_on generalizing σ d with
  | empty =>
    intro he
    have hdq : d = d' := funext fun i => he i (by simp)
    subst d
    intro m m' ν ν' hm hν hν'
    exact TraceCovolumeComparison.of_algEquiv (e.trans f.symm) (h.intertwines h') hm hν hν'
  | @insert i s hi ih =>
    intro he
    let r := Function.update d i (d' i)
    have hr (j) : θ (r j : D) = r j := by
      by_cases hji : j = i
      · subst j; simp [r,hd']
      · simp [r,hji,hd]
    obtain ⟨u,hu,_,ht⟩ := h.exists_twist (diagonalGramUnit r) (matrixStar_diagonalGramUnit r hr)
    apply TraceCovolumeComparison.trans_twist hσ u hu
    · let p := finSuccEquiv' i
      let c := fun j : Fin n => d (p.symm (some j))
      have hc (j : Fin n) : θ (c j : D) = c j := hd _
      have h₁ : d ∘ p.symm = adjoinGramEntry c (d i) := by
        funext j; cases j <;> rfl
      have h₂ : r ∘ p.symm = adjoinGramEntry c (d' i) := by
        funext j
        cases j with
        | none => exact Function.update_self _ _ _
        | some j =>
          have hji : p.symm (some j) ≠ i := by rw [← finSuccEquiv'_symm_none i]; exact p.symm.injective.ne (by simp)
          exact Function.update_of_ne hji _ _
      have ha := h.reindex_diagonal p
      have hb := ht.reindex_diagonal p
      rw [h₁] at ha
      rw [h₂] at hb
      intro m m' ν ν' hm hν hν'
      exact step σ hσ u hu _ c (d i) (d' i) hc (hd i) (hd' i) ha hb hm hν hν'
    · apply ih (hσ.twist u hu) hr ht
      intro j hj
      by_cases hji : j = i
      · subst j; simp [r]
      · exact (Function.update_of_ne hji _ _).trans (he j (by simp [hji,hj]))

end Comparison

/-- It suffices to compare two forms obtained by adjoining one symmetric
unit to the same nonempty diagonal form over a division algebra. -/
theorem unitarySimilitudeInnerTwistCovolume_of_singleEntry
    (step : ∀ (B : Type) [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
      (D : Type) [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
      (θ : AlgebraInvolution ℚ D), θ.IsSecondKind → ∀ (n : ℕ) [NeZero n]
      (ρ : AlgebraInvolution ℚ B), ρ.IsSecondKind →
      ∀ (u : Bˣ) (hu : ρ (u:B) = u) (E : B ≃ₐ[ℚ] Matrix (Option (Fin n)) (Option (Fin n)) D)
        (c : Fin n → Dˣ) (a b : Dˣ),
        (∀ i, θ (c i : D) = c i) → θ (a:D) = a → θ (b:D) = b →
        IsMatrixAdjoint ρ θ E (diagonalGramUnit (adjoinGramEntry c a)) →
        IsMatrixAdjoint (ρ.hermitianTwist u hu) θ E (diagonalGramUnit (adjoinGramEntry c b)) →
        TraceCovolumeComparison ρ (ρ.hermitianTwist u hu)) :
    UnitarySimilitudeInnerTwistCovolumeStatement := by
  intro B _ _ _ _ σ hσ u hu m m' ν ν' hm hν hν'
  obtain ⟨n,hn,D,_,_,_,θ,e,g,hθ,hg⟩ := σ.exists_matrixAdjoint hσ
  cases n with
  | zero => exact (hn.out rfl).elim
  | succ n =>
    by_cases hz : n = 0
    · subst n
      have hdiv (x : B) (hx : x ≠ 0) : IsUnit x := by
        have hp : e x 0 0 ≠ 0 := by
          intro hz
          apply hx
          apply e.injective
          rw [map_zero]
          ext i j
          rw [show i = 0 by omega, show j = 0 by omega]
          exact hz
        let d : Fin 1 → Dˣ := fun _ => Units.mk0 _ hp
        have he : (diagonalGramUnit d : Matrix (Fin 1) (Fin 1) D) = e x := by
          ext i j
          rw [show i = 0 by omega, show j = 0 by omega, diagonalGramUnit_val,
            Matrix.diagonal_apply_eq]
          rfl
        have ht := (diagonalGramUnit d).isUnit.map e.symm
        rwa [he, e.symm_apply_apply] at ht
      exact hm.covolume_eq_of_division σ hσ u hu hdiv hν hν'
    let : NeZero n := ⟨hz⟩
    obtain ⟨e₁,d,hd,h₁⟩ := hg.exists_diagonal
    obtain ⟨e₂,d',hd',h₂⟩ := (hg.twist u hu).exists_diagonal
    exact TraceCovolumeComparison.of_diagonal_entries (step B D θ hθ n) hσ hd hd' h₁ h₂ hm hν hν'

end Langlands.Global
