import Langlands.Endoscopy.Weighted.CentralProjection.CongruenceProduct
import Langlands.Endoscopy.Weighted.CentralProjection.QuotientChart
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Local product from the hyperspecial and Lie normalizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme.Lie

universe u v w x y z

/-- Local exponential coordinates with the corresponding Lie measure on a
sufficiently small open neighborhood of zero. -/
structure MeasuredExponential {L : Type*} {M : Type*} [Zero L] [One M]
    [TopologicalSpace L] [TopologicalSpace M] [MeasurableSpace L] [MeasurableSpace M]
    (dL : Measure L) (dm : Measure M) where
  exp : OpenPartialHomeomorph L M
  zero_mem : 0 ∈ exp.source
  exp_zero : exp 0 = 1
  volume : ∀ A : Set L, IsOpen A → 0 ∈ A → A ⊆ exp.source → dm (exp '' A) = dL A

open scoped CategoryTheory.MonObj

/-- Hyperspecial ambient normalization, conjugation of the stabilizer, and
product Lie normalization imply the common local Haar factor. -/
def NormalizedProductStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
    (G₀ Z₀ H₀ : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G₀.X.hom] [IsAffineHom Z₀.X.hom] [IsAffineHom H₀.X.hom]
    [Smooth Z₀.X.hom] [ConnectedSpace Z₀.X.left] [Smooth H₀.X.hom] [ConnectedSpace H₀.X.left],
    ResidueIsogeny K G₀ Z₀ H₀ →
    ∀ (G : Type v) (Z : Type w) (H : Type x) [Group G] [Group Z] [Group H]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
      [TopologicalSpace Z] [NonarchimedeanGroup Z] [T2Space Z]
      [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
      [TopologicalSpace H] [NonarchimedeanGroup H] [T2Space H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
      (g : SmoothReduction I G (AffinePoints G₀ k))
      (z : SmoothReduction I Z (AffinePoints Z₀ k))
      (h : SmoothReduction I H (AffinePoints H₀ k))
      (dg : Measure G) (dz : Measure Z) (dh : Measure H)
      [IsHaarMeasure dg] [IsHaarMeasure dz] [IsHaarMeasure dh] [SigmaFinite dz] [SigmaFinite dh],
      dg g.integral = 1 → dz z.integral = 1 → dh h.integral = 1 →
      ∀ (f : Z × H →* G), Continuous f → EtaleProductFibers I g z h f →
        ∀ (i : Z →* G) (j : H →* G), (∀ a b, f (a,b) = i a * j b) →
        ∀ (T : Subgroup G) (S : Subgroup H) (a : G), IsStabilizer j T S a →
        (∀ b, a * i b * a⁻¹ ∈ T) →
        ∀ [MeasurableSpace T] [BorelSpace T] [MeasurableSpace S] [BorelSpace S]
          (dt : Measure T) (ds : Measure S) [IsHaarMeasure dt] [IsHaarMeasure ds]
          (X : Type y) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
          [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
          [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
          (dx : Measure X) (dy : Measure Y) [IsAddHaarMeasure dx] [IsAddHaarMeasure dy]
          [SigmaFinite dy] (ez : MeasuredExponential dx dz) (es : MeasuredExponential dy ds)
          (et : MeasuredExponential (dx.prod dy) dt),
          (∀ b ∈ ez.exp.source, ∀ c ∈ es.exp.source, (b,c) ∈ et.exp.source →
            (et.exp (b,c)).val = a * f (ez.exp b, (es.exp c).val) * a⁻¹) →
          Nonempty (LocalProduct j T S a dg dh dt ds)

end Langlands.Endoscopy.Weighted.CentralProjection
