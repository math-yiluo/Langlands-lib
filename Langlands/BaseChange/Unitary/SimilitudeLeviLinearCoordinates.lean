import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.Group.GL.FiniteProductCartan
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.UpperBruhatCells
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SphericalPi
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # General linear Borel coordinates for the leading blocks -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.QuotientIntegration Langlands.HarishChandraSchwartz

namespace Langlands.BaseChange.Unitary

private theorem mem_singletonsLevi_iff_isDiag {R : Type*} [CommRing R] {k : ℕ}
    (g : GeneralLinear k R) :
    g ∈ (BlockShape.singletons k).leviSubgroup R ↔ g.val.IsDiag := by
  constructor
  · rintro ⟨m, rfl⟩ i j hij
    have h := (BlockShape.singletons k).leviEmbedding_apply_ne R m (i := i) (j := j) 0 0 hij
    rwa [BlockShape.singletons_index, BlockShape.singletons_index] at h
  · intro hg
    have hu : IsUnit (Matrix.diagonal (fun i => g i i)) := by
      change IsUnit (Matrix.diagonal g.val.diag)
      exact (congrArg IsUnit hg.diagonal_diag).mpr g.isUnit
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] at hu
    refine ⟨BlockShape.singletonLevi R (fun i => (hu i).unit), Units.ext ?_⟩
    rw [BlockShape.leviEmbedding_singletonLevi_val]
    exact (congrArg Matrix.diagonal (funext fun i => (hu i).unit_spec)).trans hg.diagonal_diag

section Ring

variable {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
  (k : ℕ)
  (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm)

local notation "B" => BlockShape.singletons k

/-- Diagonal matrix coordinates under a continuous equivalence of coefficient rings. -/
def linearDiagonalRingEquiv [IsTopologicalRing S] : (B).leviSubgroup R ≃ₜ* (B).Levi S :=
  (subgroupContinuousMulEquiv (generalLinearRingEquiv e he he') _ _ (by
    intro g
    rw [mem_singletonsLevi_iff_isDiag, mem_singletonsLevi_iff_isDiag]
    change (∀ i j, i ≠ j → e (g i j) = 0) ↔ ∀ i j, i ≠ j → g i j = 0
    simp only [← map_zero e, e.injective.eq_iff])).trans ((B).leviEquivContinuous S).symm

theorem linearDiagonalRingEquiv_embedding [IsTopologicalRing S] (t : (B).leviSubgroup R) :
    (B).leviEmbedding S (linearDiagonalRingEquiv k e he he' t) =
      generalLinearRingEquiv e he he' t.val :=
  congrArg Subtype.val (((B).leviEquivContinuous S).apply_symm_apply _)

/-- Upper unitriangular matrix coordinates under a continuous equivalence of coefficient rings. -/
def linearRadicalRingEquiv : upperUnipotent k R ≃ₜ* (B).unipotentSubgroup S :=
  subgroupContinuousMulEquiv (generalLinearRingEquiv e he he') _ _ (by
    intro g
    simp only [BlockShape.singletons_unipotentSubgroup, mem_upperUnipotent_iff,
      generalLinearRingEquiv_apply_apply, ← map_zero e, ← map_one e, e.injective.eq_iff])

theorem linearRadicalRingEquiv_val (u : upperUnipotent k R) :
    (linearRadicalRingEquiv k e he he' u).val = generalLinearRingEquiv e he he' u.val := rfl

end Ring

section Product

variable {ι R : Type*} {S : ι → Type*} [CommRing R] [∀ i, CommRing (S i)]
  [TopologicalSpace R] [∀ i, TopologicalSpace (S i)] (k : ℕ)
  (e : R ≃+* ∀ i, S i) (he : Continuous e) (he' : Continuous e.symm)

local notation "B" => BlockShape.singletons k
local notation "κ" => generalLinearEquivPi k e he he'

/-- Diagonal matrix coordinates for a ring expressed as a product of coefficient rings. -/
def linearDiagonalEquivPi [∀ i, IsTopologicalRing (S i)] :
    (B).leviSubgroup R ≃ₜ* (∀ i, (B).Levi (S i)) := by
  let eT := subgroupContinuousMulEquiv κ ((B).leviSubgroup R)
    (Subgroup.pi Set.univ (fun i => (B).leviSubgroup (S i))) (by
      intro g
      simp only [Subgroup.mem_pi, Set.mem_univ, true_implies, mem_singletonsLevi_iff_isDiag]
      change (∀ l i j, i ≠ j → e (g i j) l = 0) ↔ ∀ i j, i ≠ j → g i j = 0
      exact ⟨fun h i j hij => e.injective ((funext fun l => h l i j hij).trans (map_zero e).symm),
        fun h l i j hij => by rw [h i j hij, map_zero]; rfl⟩)
  let eM : (∀ i, (B).leviSubgroup (S i)) ≃ₜ* (∀ i, (B).Levi (S i)) :=
    { toMulEquiv := MulEquiv.piCongrRight (fun i => ((B).leviEquivContinuous (S i)).symm.toMulEquiv)
      continuous_toFun := continuous_pi fun i =>
        ((B).leviEquivContinuous (S i)).symm.continuous.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i =>
        ((B).leviEquivContinuous (S i)).continuous.comp (continuous_apply i) }
  exact eT.trans ((piSubgroupContinuousMulEquiv _).trans eM)

theorem linearDiagonalEquivPi_embedding [∀ i, IsTopologicalRing (S i)]
    (t : (B).leviSubgroup R) (i : ι) :
    (B).leviEmbedding (S i) (linearDiagonalEquivPi k e he he' t i) = κ t.val i :=
  congrArg Subtype.val (((B).leviEquivContinuous (S i)).apply_symm_apply _)

/-- Upper unitriangular coordinates for a ring expressed as a product of coefficient rings. -/
def linearRadicalEquivPi : upperUnipotent k R ≃ₜ* (∀ i, (B).unipotentSubgroup (S i)) :=
  (subgroupContinuousMulEquiv κ _ (Subgroup.pi Set.univ (fun i => (B).unipotentSubgroup (S i))) (by
    intro g
    simp only [Subgroup.mem_pi, Set.mem_univ, true_implies, BlockShape.singletons_unipotentSubgroup,
      mem_upperUnipotent_iff, generalLinearEquivPi_apply]
    constructor
    · intro h
      refine ⟨fun i j hij => e.injective ((funext fun l => (h l).1 i j hij).trans (map_zero e).symm),
        fun i => e.injective ((funext fun l => (h l).2 i).trans (map_one e).symm)⟩
    · intro h l
      exact ⟨fun i j hij => by rw [h.1 i j hij, map_zero]; rfl,
        fun i => by rw [h.2 i, map_one]; rfl⟩)).trans (piSubgroupContinuousMulEquiv _)

theorem linearRadicalEquivPi_val (u : upperUnipotent k R) (i : ι) :
    (linearRadicalEquivPi k e he he' u i).val = κ u.val i := rfl

end Product

end Langlands.BaseChange.Unitary
