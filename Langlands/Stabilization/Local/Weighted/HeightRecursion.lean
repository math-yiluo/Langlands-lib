import Langlands.Stabilization.Local.Weighted.Equivariant
import Langlands.Stabilization.Local.CompactThetaExtension

/-! # Simultaneous weighted recursion in a finite interval of Levi spaces -/

noncomputable section
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w a b r

variable {ι : Type a} [Fintype ι] (C : ι → LeviChart.{u,v,w})
  {V : Type b} [AddCommGroup V] [Module ℂ V]
  (J : ∀ i, V →ₗ[ℂ] Distribution (C i).G)
  (φ : ∀ l i, SchwartzBruhat (C i).G →ₗ[ℂ] (C l).orb.almost.Q)

/-- The row above a fixed source Levi, with measures fixed. Only strict
inclusions contribute to the correction, so the other entries of `φ` are zero. -/
def WeightedRow (I : ∀ i, V →ₗ[ℂ] Dist (C i).orb.almost) (i : ι) : Prop :=
  (∀ γ, FiniteComponents (C i).orb (I i γ)) ∧
  ∀ γ f, I i γ ((C i).orb.ofCompact ((C i).orb.compact.classOf f)) =
    J i γ f - ∑ l, I l γ (φ l i f)

/-- The normalized conjugation differences `δ` generate the compact orbital
kernel in the direction required for descent. The terms `q` collect the
proper parabolics with a given Levi. The diagonal term for `φ` is displayed
as the inclusion of a compact orbital class. -/
def WeightedConjugation [PartialOrder ι] {Y : ι → Type r}
    (δ : ∀ i, Y i → Module.End ℂ (SchwartzBruhat (C i).G))
    (q : ∀ i, Y i → ∀ k, SchwartzBruhat (C i).G →ₗ[ℂ] SchwartzBruhat (C k).G) : Prop :=
  (∀ l i, ¬l < i → φ l i = 0) ∧
  (∀ i, (C i).orb.compact.kernel ≤ ⨆ y, LinearMap.range (δ i y)) ∧
  ∀ i y,
    (∀ k, ¬k < i → q i y k = 0) ∧
    (∀ γ f, J i γ (δ i y f) = ∑ k, J k γ (q i y k f)) ∧
    ∀ l f, φ l i (δ i y f) = (C l).orb.ofCompact ((C l).orb.compact.classOf (q i y l f)) +
      ∑ k, φ l k (q i y k f)

/-- The prescribed height on the generators of the source and compatibility
of Arthur's map with projected height multipliers. -/
def WeightedHeights [PartialOrder ι] (S : Set V) (h : ∀ i, V → (C i).A)
    (p : ∀ l i, (C l).A → (C i).A) : Prop :=
  Submodule.span ℂ S = ⊤ ∧
  (∀ i γ, γ ∈ S → ∀ f b, J i γ ((C i).height.compactCut b f) = b (h i γ) * J i γ f) ∧
  ∀ l i, l < i → (C l).AlmostHeight (C i) (p l i) (φ l i) ∧
    ∀ γ, γ ∈ S → p l i (h l γ) = h i γ

end Langlands.Stabilization.Local.Weighted
