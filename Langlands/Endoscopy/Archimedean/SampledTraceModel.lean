import Langlands.Endoscopy.Archimedean.InducedSpectralImage
import Langlands.Endoscopy.Archimedean.CompactTraceSection
import Langlands.Endoscopy.Archimedean.SampleInterpolation

/-! # An ordinary trace model from imaginary characters and regular samples -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Archimedean
open MW SimultaneousTransfer PW PW.Levi PW.Levi.Characters SpectralChamber InfinitesimalBlocks
open Langlands.Stabilization.Local
open Langlands.Stabilization.Local.WeightedReal (AxisPoint)

universe u w d k y l i v t a b c r p q o x g z

namespace CompactTransfer

/-- A trace model with prescribed transform, action, characters and inducing spectrum. -/
structure TraceRealization (A : Tests.{u,v}) {L : Type l} {X : Type x}
    (C : L → Characters.{x,k,b,c,a} X) (Φ : A.test →ₗ[ℂ] Families (data C))
    {W : Type w} [Group W] (σ : W →* (Families (data C) ≃L[ℂ] Families (data C)))
    (I : Spectrum.{g,z} A.test) [PartialOrder I.Label] where
  finite : Finite L
  spectral : SpectralImage C Φ σ
  interpolate : Interpolation A I
  link : SupportLink I (spectrum (data C) (types C) Φ)

/-- Retain the prescribed data when forming the ordinary model. -/
def TraceRealization.model {A : Tests.{u,v}} {L : Type l} {X : Type x}
    {C : L → Characters.{x,k,b,c,a} X} {Φ : A.test →ₗ[ℂ] Families (data C)}
    {W : Type w} [Group W] {σ : W →* (Families (data C) ≃L[ℂ] Families (data C))}
    {I : Spectrum.{g,z} A.test} [PartialOrder I.Label] (Q : TraceRealization A C Φ σ I) :
    TraceModel.{u,v,x,l,k,b,c,a,w,g,z} A X where
  Levi := L
  finite := Q.finite
  C := C
  W := W
  action := σ
  transport := Q.spectral.transport
  Φ := Φ
  image := Q.spectral.image
  inducing := I
  interpolate := Q.interpolate
  link := Q.link

end CompactTransfer

open CompactTransfer

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The imaginary trace image and a sampled interpolation system give an
ordinary trace model and one linear section with uniform compact type bounds. -/
def SampledTraceModelStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    [T2Space (rationalPoints G)] [mG : MeasurableSpace (rationalPoints G)] [bG : BorelSpace (rationalPoints G)]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (R : RealReductiveGroup 𝔸 (rationalPoints G)), R.IsInnerType →
    ∀ (ht : (rationalTwist α).IsTopological) (base : rationalPoints G) (ω : rationalPoints G →* ℂ),
    UnitaryCharacter ω → ∀ (vol : Measure (rationalPoints G)) [vol.IsHaarMeasure]
    {A : LeviSpace α} {L : Type l} (E : LeviEnumeration A L)
    {I : Type i} {M : Type v} {N : Type t} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} [Finite P.weylGroup]
    {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ} (B : L → InfinitesimalBlocks.{i,v,t,a,k,b,c} P θ ν)
    (C : ∀ m, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist α) ω (B m).Index)
    (H : E.WeylCharts C) (δ : M →ₗ[ℝ] ℂ) (j : ∀ m, (B m).LocalType → SpectralType P θ)
    (h : LeviTraceData.data C = data (family B j)),
    (∀ m, (B m).Labels δ (j m)) → E.CentralTransport B C →
    let Y := Tests.smooth R (rationalTwist α) ht base
    letI : MeasurableSpace Y.G := mG
    letI : BorelSpace Y.G := bG
    let D := LeviTraceData.data C
    let K := family B j
    (∀ T : Y.test →ₗ[ℂ] (AxisPoint D → ℂ), LeviTraceData.IsTraceFamily C vol T →
      ∀ z, z ∈ LinearMap.range T ↔ ∃ f, H.Compatible f ∧ WeightedReal.axisValues D f = z) →
    (∃! Φ : Y.test →ₗ[ℂ] Families (data K), LeviTraceData.IsTraceFamily C vol ((onTwists h).comp Φ)) ∧
    ∀ Φ : Y.test →ₗ[ℂ] Families (data K), LeviTraceData.IsTraceFamily C vol ((onTwists h).comp Φ) →
      ∃ ρ, H.Formula ρ ∧ ∀ {J : L → Type r} (U : ∀ m, (K m).blocks.Coordinates (J m))
        (s : ∀ m, J m → ℕ), (∀ m n, {p | s m p = n}.Finite) →
        ∀ (Z : TypeExhaustion Y) (S : ∀ n, SampleLevel.{u,u,p,q,o,x} Y base vol ω Z n),
        (∀ n, (S n).Covers) → (∀ n i f, ((S n).samples i).Expands K (Φ f) f) →
        (∀ m p (y : imaginary (K m).blocks.dim), traceAt K Φ m ((U m).basis p) y.val ∈
          (S (s m p)).closedSpan) →
        let I₀ := inducing K U s Φ
        letI : PartialOrder I₀.Label := (inferInstance : PartialOrder ℕ)
        (∃ Q : TraceRealization Y K Φ (changeAction h ρ) I₀, Q.interpolate.lowest = Z.types) ∧
          Y.LinearBounds K Φ (changeAction h ρ)

end Langlands.Endoscopy.Archimedean
