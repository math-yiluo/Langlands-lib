import Langlands.Endoscopy.Weighted.CentralProjection.ResidueCount
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.MeasureTheory.Group.Measure

/-! # Hyperspecial measures on a central product -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme.Lie

universe u v w x

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- A smooth affine integral model in coordinates, including the chosen compact
open subgroup, residue group, and the open kernel of the reduction homomorphism. -/
structure SmoothReduction (G : Type v) [Group G] [TopologicalSpace G]
    (D : Type w) [Group D] where
  integral : OpenSubgroup G
  compact : IsCompact (integral : Set G)
  red : integral →* D
  first : OpenSubgroup G
  mem_first : ∀ g : G, g ∈ first ↔ ∃ h : g ∈ integral, red ⟨g, h⟩ = 1
  coordinates : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A),
    Algebra.FormallySmooth R A ∧ ∃ (e : integral ≃ (A →ₐ[R] R))
      (d : D ≃ (A →ₐ[R] R ⧸ I)), ∀ g, d (red g) = (Ideal.Quotient.mkₐ R I).comp (e g)

/-- Coordinates on each étale fiber over a point reducing to the identity.
The distinguished point of its special fiber is the pair of identities. -/
def EtaleProductFibers {G : Type v} {Z : Type w} {H : Type x}
    [Group G] [Group Z] [Group H] [TopologicalSpace G] [TopologicalSpace Z] [TopologicalSpace H]
    {D E F : Type u} [Group D] [Group E] [Group F]
    (g : SmoothReduction I G D) (z : SmoothReduction I Z E) (h : SmoothReduction I H F)
    (f : Z × H →* G) : Prop :=
  (∀ a ∈ z.first, ∀ b ∈ h.first, f (a,b) ∈ g.first) ∧
  ∀ t ∈ g.first, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
    Algebra.FormallyEtale R B ∧
    ∃ (e : {p : Z × H // p.1 ∈ z.integral ∧ p.2 ∈ h.integral ∧ f p = t} ≃ (B →ₐ[R] R))
      (b : B →ₐ[R] R ⧸ I), ∀ p, (Ideal.Quotient.mkₐ R I).comp (e p) = b ↔
        p.val.1 ∈ z.first ∧ p.val.2 ∈ h.first

/-- For compatible smooth reductions and étale product fibers, any smaller
open subgroup box in the first congruence groups has its product volume. -/
def CongruenceProductStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
    (G₀ Z₀ H₀ : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G₀.X.hom] [IsAffineHom Z₀.X.hom] [IsAffineHom H₀.X.hom]
    [Smooth Z₀.X.hom] [ConnectedSpace Z₀.X.left] [Smooth H₀.X.hom] [ConnectedSpace H₀.X.left],
    ResidueIsogeny K G₀ Z₀ H₀ →
    ∀ (G : Type v) (Z : Type w) (H : Type x) [Group G] [Group Z] [Group H]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
      [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
      [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
      [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
      (g : SmoothReduction I G (AffinePoints G₀ k))
      (z : SmoothReduction I Z (AffinePoints Z₀ k))
      (h : SmoothReduction I H (AffinePoints H₀ k))
      (dg : Measure G) (dz : Measure Z) (dh : Measure H)
      [IsHaarMeasure dg] [IsHaarMeasure dz] [IsHaarMeasure dh] [SigmaFinite dz] [SigmaFinite dh],
      dg g.integral = 1 → dz z.integral = 1 → dh h.integral = 1 →
      ∀ (f : Z × H →* G), Continuous f → EtaleProductFibers I g z h f →
        Set.BijOn f ((z.first : Set Z) ×ˢ (h.first : Set H)) g.first ∧
        ∀ (U : OpenSubgroup Z) (V : OpenSubgroup H), U ≤ z.first → V ≤ h.first →
          let L := f '' ((U : Set Z) ×ˢ (V : Set H))
          IsOpen L ∧ IsCompact L ∧ dg L = dz U * dh V

end Langlands.Endoscopy.Weighted.CentralProjection
