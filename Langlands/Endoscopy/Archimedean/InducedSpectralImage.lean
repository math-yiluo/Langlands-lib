import Langlands.Endoscopy.Archimedean.RationalSpectralTransport

/-! # The image on imaginary induced traces and the full block transform -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Archimedean
open MW SimultaneousTransfer PW PW.Levi PW.Levi.Characters SpectralChamber InfinitesimalBlocks
open Langlands.Stabilization.Local
open Langlands.Stabilization.Local.WeightedReal (AxisPoint)

universe u w d k y l i v t a b c x r s

namespace PW.Levi

/-- Read imaginary values in the original Levi coordinates after the
identification with a second family of Paley–Wiener data. -/
def onTwists {L : Type l} {J : L → Type k} {D D' : ∀ m, Data (J m)} (h : D = D') :
    Families D' →ₗ[ℂ] (AxisPoint D → ℂ) :=
  (WeightedReal.axisValues D).comp (changeData h).symm.toLinearEquiv.toLinearMap

/-- The two requirements on the Weyl action in an ordinary trace model. -/
structure SpectralImage {L : Type l} {X : Type x} (C : L → Characters.{x,k,b,c,a} X)
    {V : Type s} [AddCommGroup V] [Module ℂ V] (Φ : V →ₗ[ℂ] Families (data C))
    {W : Type r} [Group W] (σ : W →* (Families (data C) ≃L[ℂ] Families (data C))) : Prop where
  transport : ∀ s y, (fun f => values (data C) (σ s f) y) ∈
    eigenSpan C LinearMap.id (label (data C) (types C) y)
  image : LinearMap.range Φ = fixed (data C) σ

end PW.Levi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For the actual imaginary induced trace family, the axis image criterion
is equivalent to unique extension with the spectral image in block coordinates. -/
def InducedSpectralImageStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    [T2Space (rationalPoints G)] [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (R : RealReductiveGroup 𝔸 (rationalPoints G)), R.IsInnerType →
    (rationalTwist α).IsTopological → ∀ (ω : rationalPoints G →* ℂ), UnitaryCharacter ω →
    ∀ (vol : Measure (rationalPoints G)) [vol.IsHaarMeasure]
    {A : LeviSpace α} {L : Type l} (E : LeviEnumeration A L)
    {I : Type i} {M : Type v} {N : Type t} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
    (B : L → InfinitesimalBlocks.{i,v,t,a,k,b,c} P θ ν)
    (C : ∀ m, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist α) ω (B m).Index)
    (H : E.WeylCharts C) (δ : M →ₗ[ℝ] ℂ) (j : ∀ m, (B m).LocalType → SpectralType P θ)
    (h : LeviTraceData.data C = data (family B j)),
    (∀ m, (B m).Labels δ (j m)) → E.CentralTransport B C →
    let V := OmegaRepresentation.tests R (rationalTwist α)
    let D := LeviTraceData.data C
    (∃! T : V →ₗ[ℂ] (AxisPoint D → ℂ), LeviTraceData.IsTraceFamily C vol T) ∧
    ∀ T : V →ₗ[ℂ] (AxisPoint D → ℂ), LeviTraceData.IsTraceFamily C vol T →
    ((∀ z, z ∈ LinearMap.range T ↔ ∃ f, H.Compatible f ∧ WeightedReal.axisValues D f = z) ↔
      (∃! Φ : V →ₗ[ℂ] Families (data (family B j)), (onTwists h).comp Φ = T) ∧
      ∀ Φ : V →ₗ[ℂ] Families (data (family B j)), (onTwists h).comp Φ = T →
        LinearMap.ker Φ = LinearMap.ker T ∧
        ∃ ρ, H.Formula ρ ∧ SpectralImage (family B j) Φ (changeAction h ρ))

end Langlands.Endoscopy.Archimedean
