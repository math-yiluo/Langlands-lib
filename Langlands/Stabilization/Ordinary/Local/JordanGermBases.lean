import Langlands.Stabilization.Ordinary.Local.JordanGermDimension
import Langlands.Stabilization.Ordinary.Local.TraceGermSpans

/-! # Ordinary and stable bases of germs from nearby regular rows -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- The subspace has a finite basis of individual rows indexed in the prescribed set. -/
def HasGermRowBasis {I M : Type} [AddCommGroup M] [Module ℂ M]
    (L : Submodule ℂ M) (r : I → M) (V : Set I) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L, ∀ k, ∃ a ∈ V, r a = (b k).val

/-- Near a finite trace set with finite Jordan lists, the ordinary and stable
geometric distributions have bases of Shalika images of ambient regular rows
in every prescribed neighborhood. -/
def JordanGermBasesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)), (∀ i, IsClosed (Set.range (H.embed i))) →
    ∀ (G : H.I → Component (AtPlace F (Sum.inr v))) (j : ∀ i, (H.C i).G ⟶ (G i).G),
    (∀ i, IsLeviIn (j i)) → ∀ (m : H.Measures) (hc : m.Converges), m.Coherent →
    ∀ (D : ∀ i (a : H.Reg i), H.Representatives i a) (J : Type s) (n : H.I → J → ℕ)
      (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let π := fun i => orbitalTraces (H.C i) (n i) (ρ i)
    let p : H.Index → J → AtPlace F (Sum.inr v) := fun a => π a.1 a.2.val
    ∀ (T : Finset (J → AtPlace F (Sum.inr v)))
      (S : ∀ i, (J → AtPlace F (Sum.inr v)) → Finset (H.C i).points)
      (U : ∀ i, (H.C i).points → Finset (H.C i).points),
    (∀ i, CoversSemisimpleTraces (H := H) i (π i) T (S i)) →
    (∀ i, CoversCentralizerUnipotents (H.C i) T (S i) (U i)) →
    letI : Fintype H.I := @Fintype.ofFinite _ H.finite
    let C := (T : Set (J → AtPlace F (Sum.inr v)))
    let R := {a : H.Index | (G a.1).StronglyRegular (rationalPoints.map (j a.1) a.2.val)}
    let A := m.tests hc
    let s := stableCoefficients m hc D
    let L := geometricAt A (regularNear A p C)
    let B := L ⊓ stableDual A s
    L = supportedOn A p C ∧
    Module.finrank ℂ B ≤ Module.finrank ℂ L ∧
    Module.finrank ℂ L ≤ ∑ i, ∑ t ∈ T, ∑ a ∈ S i t, (U i a).card ∧
    ShalikaRepresentative A p C (shalikaProjection A p C) ∧
    ∀ (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
      ∀ V ∈ 𝓝ˢ C, HasGermRowBasis L (g ∘ A.eval) (p ⁻¹' V ∩ R) ∧
        HasGermRowBasis B (g ∘ stableRow A s) (p ⁻¹' V ∩ R)

end Langlands.Stabilization.Ordinary.Local
