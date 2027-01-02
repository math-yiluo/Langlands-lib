import Langlands.Endoscopy.Archimedean.ComponentSmoothTests
import Langlands.Endoscopy.Archimedean.SampledTraceModel
import Langlands.Endoscopy.Archimedean.RealMatchedTwists

/-! # Transport the trace model to the orbital chart of a real component -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.RealReductive
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open GeometricTransfer SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open PW PW.Levi PW.Levi.Characters InfinitesimalBlocks SpectralChamber

universe u v w a b c d e r l s t n g

/-- Conditions for the orbital component model to give the same spectral
projections and transferred rows as the representation model. -/
def AgreesOnTests {I : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
    {A Y : Tests.{0,0}} (E : A.test ≃ₗ[ℂ] Y.test) {L : Type l}
    (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ν)
    (j : ∀ m, (B m).LocalType → SpectralType P θ) (δ : M →ₗ[ℝ] ℂ)
    (Φ : A.test →ₗ[ℂ] Families (data (family B j)))
    (T : TraceModel.{0,0,v,l,b,c,d,a,s,t,n} Y (SpectralType P θ))
    (D : BlockPresentation T) : Prop :=
  (∀ (S : Set (SpectralType P θ)) f g, T.Φ (E f) = T.cut S (E g) ↔
    Φ f = project (data (family B j)) (types (family B j)) S (Φ g)) ∧
  ∀ q m (F : Parameter m → A.test → ℂ),
    (F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,0} B j δ Φ q m ↔
      (fun z f => F z (E.symm f)) ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,0}
        D.B D.j D.δ (D.transform T) q m) ∧
    (Expansion (family B j) Φ q F ↔ Expansion T.C T.Φ q (fun z f => F z (E.symm f)))

set_option maxHeartbeats 900000 in
/-- Any trace realization on the representation tests gives the orbital
component model, preserving type cuts and whole families of twist identities. -/
def ComponentTraceModelStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} (C : KOrbital.Component α),
    letI := C.affine
    letI := C.finiteType
    letI := rationalPoint_t2Space ℝ G
    ∀ {𝔸 : Type g} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
      [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
      (R : RealReductiveGroup 𝔸 (rationalPoints G)) (ht : (rationalTwist α).IsTopological)
      (base : rationalPoints G),
      let A := Tests.smooth R (rationalTwist α) ht base
      let Y := component C (cartanChoice R)
      ∃ E : A.test ≃ₗ[ℂ] Y.test, (∀ f, (E f).val = f.val) ∧
      ∀ {I : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
        [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
        {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ν)
        (j : ∀ m, (B m).LocalType → SpectralType P θ) (δ : M →ₗ[ℝ] ℂ),
        (∀ m, (B m).Labels δ (j m)) →
        ∀ (Φ : A.test →ₗ[ℂ] Families (data (family B j))) {W : Type s} [Group W]
          (σ : W →* (Families (data (family B j)) ≃L[ℂ] Families (data (family B j))))
          (J : Spectrum.{t,n} A.test) [PartialOrder J.Label],
          TraceRealization A (family B j) Φ σ J →
            Y.LinearBounds (family B j) (Φ.comp E.symm.toLinearMap) σ ∧
            ∃ (T : TraceModel.{0,0,v,l,b,c,d,a,s,t,n} Y (SpectralType P θ))
              (D : BlockPresentation T), AgreesOnTests.{u,v,w,a,b,c,d,e,r,l,s,t,n} E B j δ Φ T D

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
