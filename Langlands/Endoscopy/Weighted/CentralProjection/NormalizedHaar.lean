import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProduct
import Langlands.Endoscopy.Weighted.CentralProjection.ClassSum

/-! # Hyperspecial and exponential data for a pair of quotient measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme.Lie QuotientIntegration

universe u v w x y z

/-- The integral models, product map, and Lie coordinates for two given
quotient measures, prior to comparing volumes. -/
structure HaarNormalizationData {G : Type v} {H : Type x} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G)
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    (ν : Measure (LeftQuotient T)) (ν' : Measure (LeftQuotient S)) where
  closedT : IsClosed (T : Set G)
  closedS : IsClosed (S : Set H)
  [t2G : T2Space G]
  [countG : SecondCountableTopology G]
  [t2H : T2Space H]
  [countH : SecondCountableTopology H]
  [nbH : NonarchimedeanGroup H]
  R : Type u
  [ringR : CommRing R]
  I : Ideal R
  [complete : IsAdicComplete I R]
  k : Type u
  K : Type u
  [fieldk : Field k]
  [fink : Fintype k]
  [fieldK : Field K]
  [algK : Algebra k K]
  [closedK : IsAlgClosed K]
  G₀ : GroupScheme (Spec (CommRingCat.of k))
  Z₀ : GroupScheme (Spec (CommRingCat.of k))
  H₀ : GroupScheme (Spec (CommRingCat.of k))
  [affG : IsAffineHom G₀.X.hom]
  [affZ : IsAffineHom Z₀.X.hom]
  [affH : IsAffineHom H₀.X.hom]
  [smoothZ : Smooth Z₀.X.hom]
  [connZ : ConnectedSpace Z₀.X.left]
  [smoothH : Smooth H₀.X.hom]
  [connH : ConnectedSpace H₀.X.left]
  iso : ResidueIsogeny K G₀ Z₀ H₀
  Z : Type w
  [groupZ : Group Z]
  [topZ : TopologicalSpace Z]
  [nbZ : NonarchimedeanGroup Z]
  [t2Z : T2Space Z]
  [msZ : MeasurableSpace Z]
  [borelZ : BorelSpace Z]
  [countZ : SecondCountableTopology Z]
  g : SmoothReduction I G (AffinePoints G₀ k)
  zmodel : SmoothReduction I Z (AffinePoints Z₀ k)
  h : SmoothReduction I H (AffinePoints H₀ k)
  dg : Measure G
  dz : Measure Z
  dh : Measure H
  [hg : IsHaarMeasure dg]
  [hz : IsHaarMeasure dz]
  [hh : IsHaarMeasure dh]
  [sigZ : SigmaFinite dz]
  [sigH : SigmaFinite dh]
  massG : dg g.integral = 1
  massZ : dz zmodel.integral = 1
  massH : dh h.integral = 1
  f : Z × H →* G
  continuous : Continuous f
  fibers : EtaleProductFibers I g zmodel h f
  i : Z →* G
  prod : ∀ b c, f (b,c) = i b * j c
  center : ∀ b, a * i b * a⁻¹ ∈ T
  dt : Measure T
  ds : Measure S
  [ht : IsHaarMeasure dt]
  [hs : IsHaarMeasure ds]
  [rt : IsMulRightInvariant dt]
  [rs : IsMulRightInvariant ds]
  [regT : dt.Regular]
  [regS : ds.Regular]
  compatible : IsCompatible T dg dt ν
  compatible' : IsCompatible S dh ds ν'
  X : Type y
  Y : Type z
  [addX : AddCommGroup X]
  [addY : AddCommGroup Y]
  [topX : TopologicalSpace X]
  [topAddX : IsTopologicalAddGroup X]
  [msX : MeasurableSpace X]
  [borelX : BorelSpace X]
  [topY : TopologicalSpace Y]
  [topAddY : IsTopologicalAddGroup Y]
  [msY : MeasurableSpace Y]
  [borelY : BorelSpace Y]
  dx : Measure X
  dy : Measure Y
  [haarX : IsAddHaarMeasure dx]
  [haarY : IsAddHaarMeasure dy]
  [sigY : SigmaFinite dy]
  ez : MeasuredExponential dx dz
  es : MeasuredExponential dy ds
  et : MeasuredExponential (dx.prod dy) dt
  exp_prod : ∀ b ∈ ez.exp.source, ∀ c ∈ es.exp.source, (b,c) ∈ et.exp.source →
    (et.exp (b,c)).val = a * f (ez.exp b, (es.exp c).val) * a⁻¹

/-- The two quotient measures arise from the hyperspecial and conjugated
Lie product conventions. -/
def NormalizedHaar {G : Type v} {H : Type x} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G)
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    (ν : Measure (LeftQuotient T)) (ν' : Measure (LeftQuotient S)) : Prop :=
  Nonempty (HaarNormalizationData.{u,v,w,x,y,z} j T S a ν ν')

/-- With the stabilizer identified, these normalizations give the matched
Haar data used for a summand in the class decomposition. -/
def NormalizedHaarStatement : Prop :=
  ∀ {G : Type v} {H : Type x} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G)
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    (ν : Measure (LeftQuotient T)) (ν' : Measure (LeftQuotient S)),
    IsStabilizer j T S a → NormalizedHaar.{u,v,w,x,y,z} j T S a ν ν' →
      Nonempty (MatchedHaar j T S a ν ν')

end Langlands.Endoscopy.Weighted.CentralProjection
