import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates

/-! # Singular transfer rows from ordinary Shalika coordinates -/

noncomputable section

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- The regular transfer of each source coordinate agrees near the stable
class with the corresponding column of the proposed singular matrix. -/
def MatchesGermRows {A B : Tests.{u,v}} (m : Matching A B)
    {F : Filter A.Index} {H : Filter B.Index}
    {J : Type w} {K : Type z} [Fintype K]
    (b : Module.Basis J ℂ (geometricAt A F)) (d : Module.Basis K ℂ (geometricAt B H))
    {g : Dist A →ₗ[ℂ] Dist A} {h : Dist B →ₗ[ℂ] Dist B}
    (hg : IsGerm A F g) (hh : IsGerm B H h) (Δ : K → J → ℂ) : Prop :=
  ∀ᶠ y in H, ∀ hy : y ∈ m.regular, ∀ j,
    (∑ i ∈ (m.coeff ⟨y, hy⟩).support,
      m.coeff ⟨y, hy⟩ i * shalikaCoord b hg i j) =
      ∑ k, shalikaCoord d hh y k * Δ k j

/-- The singular matrix is determined by regular rows and the two diagonal
Shalika expansions. It expresses transpose transfer on the stable basis
in the source basis, in the order of Arthur I (6.1). -/
def SingularTransferStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (m : Matching A B) (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T →
    ∀ (F : Filter A.Index) (H : Filter B.Index), RowsNear m F H → Detects B H m.regular →
    ∀ (J : Type w) (K : Type z) [Fintype J] [Fintype K]
    (b : Module.Basis J ℂ (geometricAt A F)) (d : Module.Basis K ℂ (geometricAt B H))
    (g : Dist A →ₗ[ℂ] Dist A) (h : Dist B →ₗ[ℂ] Dist B)
    (hg : IsGerm A F g) (hh : IsGerm B H h),
    (∃! Δ, MatchesGermRows m b d hg hh Δ) ∧
    ∀ Δ, MatchesGermRows m b d hg hh Δ ↔
      ∀ k, T.dualMap (d k).val = ∑ j, Δ k j • (b j).val

end Langlands.Stabilization.Ordinary.Local
