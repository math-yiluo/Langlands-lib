import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Shalika coordinates on a detecting set of regular indices -/

noncomputable section

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

/-- At a regular index, take the coefficients of the ordinary or stable orbital
   germ in the chosen basis of the local dual. -/
def shalikaCoord {A : Tests.{u,v}} {F : Filter A.Index} {J : Type w}
    (b : Module.Basis J ℂ (geometricAt A F)) {g : Dist A →ₗ[ℂ] Dist A}
    (hg : IsGerm A F g) (i : A.Index) (j : J) : ℂ :=
  b.repr ⟨g (A.eval i), hg.1 ⟨A.eval i, rfl⟩⟩ j

/-- Interpolation and recovery in the expansions of Arthur, *A stable trace
formula III*, §3, (3.4) and (3.7). A single linear choice of test realizes
all coefficient vectors. Agreement on the detecting locus near the class
recovers the singular evaluations of any other representative. -/
def ShalikaCoordinatesStatement : Prop :=
  ∀ (A : Tests.{u,v}) (F : Filter A.Index) (J : Type w) [Fintype J]
    (b : Module.Basis J ℂ (geometricAt A F)),
    (∃ s : (J → ℂ) →ₗ[ℂ] A.Test, ∀ (c : J → ℂ) (j : J),
      (b j).val (A.classOf (s c)) = c j) ∧
    ∀ (V : Set A.Index), Detects A F V →
    ∀ (g : Dist A →ₗ[ℂ] Dist A) (hg : IsGerm A F g) (c : J → ℂ) (f : A.Q),
      (∀ᶠ i in F, i ∈ V → A.eval i f = ∑ j, shalikaCoord b hg i j * c j) ↔
      ∀ j, (b j).val f = c j

end Langlands.Stabilization.Ordinary.Local
