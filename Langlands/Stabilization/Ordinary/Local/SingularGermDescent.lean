import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # The diagonal and higher terms in descent to singular orbital distributions -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

/-- Project a distribution to the local dual using the chosen orbital germ. -/
def projectGerm {A : Tests.{u,v}} {F : Filter A.Index} {g : Dist A →ₗ[ℂ] Dist A}
    (hg : IsGerm A F g) : Dist A →ₗ[ℂ] geometricAt A F :=
  g.codRestrict _ (fun δ => hg.1 ⟨δ, rfl⟩)

/-- For a fixed ambient test compare the expanded regular descent identity
with its singular counterpart. Here `C` acts on tests, `C.dualMap` induces
distributions, and `r` and `s` collect the higher terms after separating the
diagonal Shalika terms. -/
def SingularGermDescentStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (m : Matching A B) (C : A.Q →ₗ[ℂ] B.Q), m.IsTransfer C →
    ∀ (F : Filter A.Index) (H : Filter B.Index)
    [FiniteDimensional ℂ (LocalTests A F)] [FiniteDimensional ℂ (LocalTests B H)],
    RowsNear m F H → Detects B H m.regular →
    ∀ (g : Dist A →ₗ[ℂ] Dist A) (h : Dist B →ₗ[ℂ] Dist B)
    (hg : IsGerm A F g) (hh : IsGerm B H h)
    (K : Type w) [Fintype K] (d : K → ℂ)
    (P : Module.Dual ℂ (geometricAt A F)) (Q : K → Module.Dual ℂ (geometricAt B H))
    (r : B.Index → ℂ) (s : K → B.Index → ℂ),
    (∀ᶠ i in H, i ∈ m.regular →
      P (projectGerm hg (C.dualMap (B.eval i))) + r i =
        ∑ k, d k * (Q k (projectGerm hh (B.eval i)) + s k i)) →
    (∀ δ : geometricAt B H, C.dualMap δ.val ∈ geometricAt A F) ∧
    ((∀ (δ : geometricAt B H) (hδ : C.dualMap δ.val ∈ geometricAt A F),
      P ⟨C.dualMap δ.val, hδ⟩ = ∑ k, d k * Q k δ) ↔
      ∀ᶠ i in H, i ∈ m.regular → r i = ∑ k, d k * s k i)

end Langlands.Stabilization.Ordinary.Local
