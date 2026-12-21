import Langlands.Endoscopy.Weighted.ShiftTransport
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.NhdsSet

/-! # Linear germs on geometric distributions and the ordinary Shalika germ -/

noncomputable section
universe u v w
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

variable (A : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y)

/-- Finite sums of distributions supported on the indicated semisimple classes. -/
def supportedOn (U : Set Y) : Submodule ℂ (Dist A) :=
  geometric A (fun c : U => classFilter p c.val)

/-- Proximity of geometric distributions to a set of classes as in MW II.2.1.
An assertion must hold on the entire subspace over some neighborhood. -/
def nearClasses (C : Set Y) : Filter (Dist A) :=
  (𝓝ˢ C).lift' fun U => (supportedOn A p U : Set (Dist A))

/-- The regular indices near the specified classes. -/
def regularNear (C : Set Y) : Filter A.Index := comap p (𝓝ˢ C)

/-- Germs of linear maps on distributions. A linear map on a neighborhood
subspace can be extended linearly to the full dual. -/
abbrev LinearGerm (C : Set Y) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  ↥(Set.range (fun g : Dist A →ₗ[ℂ] V => (⇑g : Germ (nearClasses A p C) V)))

/-- Pass from a representative to its linear germ. -/
def germOf (C : Set Y) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : Dist A →ₗ[ℂ] V) : LinearGerm A p C V :=
  ⟨(⇑g : Germ (nearClasses A p C) V), g, rfl⟩

/-- The testwise defining equation for a representative of the ordinary germ,
including its required range. -/
def ShalikaRepresentative (C : Set Y) (g : Dist A →ₗ[ℂ] Dist A) : Prop :=
  LinearMap.range g ≤ geometricAt A (regularNear A p C) ∧
    ∀ f : A.Q, ∀ᶠ δ in nearClasses A p C, g δ f = δ f

/-- The ordinary Shalika property of a linear germ. -/
def IsOrdinaryShalika (C : Set Y) (G : LinearGerm A p C (Dist A)) : Prop :=
  ∃ g, ShalikaRepresentative A p C g ∧ germOf A p C g = G

/-- Transpose a splitting of the projection to the local test quotient. -/
def shalikaProjection (C : Set Y) : Dist A →ₗ[ℂ] Dist A :=
  let K := vanishing A (regularNear A p C)
  let s := (K.mkQ.exists_rightInverse_of_surjective K.range_mkQ).choose
  (s.comp K.mkQ).dualMap

/-- Ordinary distribution-valued Shalika germ of MW II.2.1–II.2.2. -/
def ordinaryShalika (C : Set Y) : LinearGerm A p C (Dist A) :=
  germOf A p C (shalikaProjection A p C)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ordinaryShalika
