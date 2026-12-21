import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates
import Langlands.Endoscopy.Weighted.OrbitalSupport

/-! # Diagonal germs in the ordinary and stable expansions of Arthur III §3 -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v s w

namespace Langlands.Stabilization.Ordinary.Local.Germs

/-- Realization on a neighbourhood, independence on the regular locus `V`,
and recovery on the entire singular dual, including any second basis. -/
def DiagonalLaw {A : Tests.{u,v}} {F : Filter A.Index} {J : Type w} [Fintype J]
    (b : Module.Basis J ℂ (geometricAt A F)) (V : Set A.Index)
    (k : A.Index → J → ℂ) : Prop :=
  (∃ t : (J → ℂ) →ₗ[ℂ] A.Test, ∀ z : J → ℂ,
    ∀ᶠ i in F, A.eval i (A.classOf (t z)) = ∑ j, k i j * z j) ∧
  (∀ z z' : J → ℂ,
    (∀ᶠ i in F, i ∈ V → ∑ j, k i j * z j = ∑ j, k i j * z' j) ↔ z = z') ∧
  ∀ (C : Module.Dual ℂ (geometricAt A F)) (f : A.Q),
    (∀ᶠ i in F, i ∈ V → A.eval i f = ∑ j, k i j * C (b j)) ↔
    ∀ τ : geometricAt A F, τ.val f = C τ

/-- In (3.4) start with the ordinary diagonal coefficients in the full basis
above the stable class. Recover singular evaluations over the rational class `c`. -/
def DiagonalGermIndependence : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [DecidableEq Y]
    (p : A.Index → Y) (_P : OrbitalSpace A p) (c : Y)
    (U : Submodule ℂ (Dist A)) (J : Type w) [Fintype J]
    (b : Module.Basis J ℂ U) (part : J → Y),
    (∀ j, (b j).val ∈ geometricAt A (classFilter p (part j))) →
    ∀ (hU : geometricAt A (classFilter p c) ≤ U) (V : Set A.Index),
    Detects A (classFilter p c) V →
    ∀ (g : Dist A →ₗ[ℂ] Dist A) (hg : IsGerm A (classFilter p c) g),
    let m := fun i => (⟨g (A.eval i), hU (hg.1 ⟨A.eval i, rfl⟩)⟩ : U)
    (∀ i j, part j ≠ c → b.repr (m i) j = 0) ∧
    ∃ a : Module.Basis {j // part j = c} ℂ (geometricAt A (classFilter p c)),
      (∀ j, (a j).val = (b j.val).val) ∧
      DiagonalLaw a V (fun i j => b.repr (m i) j.val)

/-- For (3.7) take the stable orbital quotient of the auxiliary group and
the whole local basis at the stable class. -/
def StableDiagonalGermIndependence : Prop :=
  ∀ (A : Tests.{u,v}) (F : Filter A.Index) (J : Type w) [Fintype J]
    (b : Module.Basis J ℂ (geometricAt A F)) (V : Set A.Index), Detects A F V →
    ∀ (g : Dist A →ₗ[ℂ] Dist A) (hg : IsGerm A F g),
      DiagonalLaw b V (shalikaCoord b hg)

end Langlands.Stabilization.Ordinary.Local.Germs

namespace Langlands.Stabilization.Ordinary.Local

/-- The two diagonal steps in the passage from regular to singular tests. -/
def DiagonalGermsStatement : Prop :=
  Germs.DiagonalGermIndependence.{u,v,s,w} ∧ Germs.StableDiagonalGermIndependence.{u,v,w}

end Langlands.Stabilization.Ordinary.Local
