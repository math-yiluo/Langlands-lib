import Langlands.Stabilization.Local.Archimedean.ChamberCancellation

/-! # Elliptic cancellation at an arbitrary lower Levi (MW IX.5.14) -/

noncomputable section
open Classical Finset Filter MeasureTheory Langlands.GMFamily
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe u v w t r y z

variable {ι : Type w} [PartialOrder ι] {A : ι → Tests.{v,y}} (C : CompactSystem A)
  (M : ι) {V : Type t} [AddCommGroup V] [Module ℂ V]
  (ψ : ∀ G, (A G).Test →ₗ[ℂ] V) (j : (A M).Q →ₗ[ℂ] V)

/-- Restrict the compact array to the ambient groups containing `M`. -/
def upperSystem : CompactSystem (fun L : Set.Ici M => A L.val) where
  cφ L G := C.cφ L.val G.val
  diag G := C.diag G.val
  off L G := C.off L.val G.val

/-- The chamber and finite type inputs of IX.5.10 for the leading rational maps
at `M`. The index `Rep` parametrizes elliptic tempered distributions. -/
structure EllipticHeights where
  E : Type u
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  R : Finset E
  a : Submodule ℝ E
  [meas : MeasurableSpace a]
  [borel : BorelSpace a]
  ω : parabolics R a → a → ℝ
  partition : Chamber.IsPartition ω
  Rep : Type r
  B : Rep → a → a → V →ₗ[ℂ] ℂ
  shift : ∀ π μ X q, B π μ X (j q) = B π 0 X (j q)
  invertible : ∀ π q, InvertibleHeight (fun X => B π 0 X (j q))
  κ : ι → Type z
  types : ∀ G, Finset (κ G) → Submodule ℂ (A G).Test
  cover : ∀ G f, ∃ Ω, f ∈ types G Ω
  finite : ∀ L G, M ≤ L → L < G → ∀ Ω, ∃ F, types G Ω ≤
    ((types L F).map (A L).classOf).comap (C.cφ L G)
  leading : ∀ G, M < G → ∀ Ω, ∀ᶠ b in atTop, ∀ ν, DeepContours b ν →
    ∀ π f, f ∈ types G Ω →
    let U := fun X => chamberRead ω (B π) ν X (ψ G f)
    InvertibleHeight U ∧ heightHat U = heightHat (fun X => B π 0 X (j (C.cφ M G f)))

attribute [instance] EllipticHeights.norm EllipticHeights.inner EllipticHeights.fd
  EllipticHeights.meas EllipticHeights.borel

/-- Restriction commutes with the subtraction on tests. When the smaller rows
descend, every compact value at a strict ambient group has zero elliptic heights. -/
def LeviCancellationStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{v,y}} (C : CompactSystem A)
    (M : ι) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (ψ : ∀ G, (A G).Test →ₗ[ℂ] V) (j : (A M).Q →ₗ[ℂ] V),
    (∀ G, ¬ M ≤ G → ψ G = 0) →
    (∀ f, ψ M f = j ((A M).classOf f)) →
    (∀ G : Set.Ici M, ∀ f, rationalTheta (upperSystem C M) (fun L => ψ L.val) G f =
      rationalTheta C ψ G.val f) ∧
    ∀ (H : EllipticHeights.{u,v,w,t,r,y,z} C M ψ j) G, M < G →
      (∀ L, L < G → ∀ h, C.compactTheta ψ L ((A L).classOf h) = rationalTheta C ψ L h) →
      ∀ f q, rationalTheta C ψ G f = j q → ∀ π X, H.B π 0 X (j q) = 0

end Langlands.Stabilization.Local.Archimedean
