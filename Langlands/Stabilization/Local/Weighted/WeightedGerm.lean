import Langlands.Stabilization.Local.Weighted.Germs

/-! # Extraction of the maximal Levi term in a weighted Shalika expansion -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

variable (A B : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y]

/-- Proximity restricted to distributions supported on the equisingular parameters `E`. -/
def equisingularNear (p : A.Index → Y) (C E : Set Y) : Filter (Dist A) :=
  nearClasses A p C ⊓ 𝓟 (supportedOn A p E : Set (Dist A))

/-- Sum of the proper Levi terms, evaluated in the ambient invariant dual.
`J l` is the weighted integral for `l` and `h l` the lower germ representative. -/
def properLeviTerms {ι : Type x} [Fintype ι] (T : ι → Tests.{u,v})
    (J : ∀ l, Dist (T l) →ₗ[ℂ] Dist B) (h : ∀ l, Dist A →ₗ[ℂ] Dist (T l)) :
    Dist A →ₗ[ℂ] Dist B :=
  ∑ l, (J l).comp (h l)

variable (F : Filter (Dist A)) (p : B.Index → Y) (C : Set Y)
  (I P : Dist A →ₗ[ℂ] Dist B)

/-- Locality of the difference of the integral and the proper terms.
The neighborhood may depend on the locally vanishing test. -/
def WeightedLocality : Prop :=
  ∀ f ∈ vanishing B (regularNear B p C), ∀ᶠ γ in F, I γ f = P γ f

/-- Projection of the difference onto the local dual. -/
def weightedProjection : Dist A →ₗ[ℂ] Dist B :=
  (shalikaProjection B p C).comp (I - P)

/-- The germ of the maximal term, using the linear projection representative. -/
def weightedShalika : Germ F (Dist B) :=
  ↑(⇑(weightedProjection A B p C I P))

/-- The top term is supported on the specified classes and completes the expansion.
The equality for each test holds on a possibly test-dependent neighborhood. -/
def WeightedExpansion (g : Dist A →ₗ[ℂ] Dist B) : Prop :=
  LinearMap.range g ≤ supportedOn B p C ∧
    ∀ f : B.Q, ∀ᶠ γ in F, I γ f = g γ f + P γ f

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.equisingularNear
#check Langlands.Stabilization.Local.Weighted.weightedShalika
#check Langlands.Stabilization.Local.Weighted.WeightedExpansion
