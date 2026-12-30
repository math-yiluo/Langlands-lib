import Langlands.Stabilization.Local.Archimedean.RealKGeometry
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicPoles
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicRho
import Langlands.Stabilization.Local.Archimedean.RealSpectralComparison

/-! # Conditional comparison on a real K-space (MW IX.7.4) -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedReal Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe w r k l p z x b y u a j t e v i d m n c s

/-- IX.6.7, IX.6.9 and IX.6.10 under (Hyp), induction, the links, transfer
and the spectral hypotheses of IX.7.4. The coefficient comparison is given
on every decomposition of a tempered input. -/
def RealKComparisonStatement : Prop :=
  RealKGeometryStatement.{w,r,k,l,p,z,x,b,y,u,a,j,t} →
  RealEndoscopicRhoStatement.{0,0,w,r,k,l,p,t,x,e,n,c,d,m,j,z} →
  RealEndoscopicBoundsStatement.{0,0,w,r,k,l,p,t,x,s,j,z,v,e,d} →
  RealEndoscopicPolesStatement.{0,0,w,r,k,l,p,t,x,s,j,z,e,v,d} →
  RealSpectralComparisonStatement.{e,v,i,d,0,s,m,d,z} →
  RealGeometricComparisonStatement.{w,r,k,l,j,u,a,z,b,y} →
  RealThetaFibresStatement.{0,0,w,r,k,l,p,t,x,a,b,z,y,j} →
  RealComponentSupportStatement.{w,r,k,l,j,u,z} →
  RealIntegralLinkStatement → LinkExpansion.RegroupStatement.{a,l,z,b,y} →
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} → RealSupportDetectionStatement →
  RhoSpectrumStatement.{e,d,m,0} → EndoscopicFamily.FamilyStatement.{0,0,w,r,t,k,l} →
  StableFourierComparisonStatement.{e,v,i,d,0,m,s} → GammaOneStatement →
  GammaContinuationStatement.{e,v,i} → GammaOneSeparationStatement.{v,i} →
  SigmaStabilityStatement.{v,i,e,d,0,s} → ChamberCancellationStatement.{e,0,0,0,0,0,0} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W),
    D.Hyp → D.Induction → D.Links → D.Support →
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {H : Submodule ℝ E} [MeasurableSpace H] [BorelSpace H]
    (ω : parabolics Φ H → H → ℝ), Chamber.IsPartition ω →
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Submodule ℂ (H → ℂ)} (Γ : GammaPresentation U V)
    (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
    {O : Type d} [AddCommGroup O] [Module ℂ O] (L : Submodule ℂ O)
    {M : Type m} [AddCommGroup M] [Module ℂ M]
    (I : O →ₗ[ℂ] M →ₗ[ℂ] 𝓢(H, ℂ)) (R : C.Q →ₗ[ℂ] M) {J : Type i} {τ : Type s}
    (T : EllipticTests Γ (⊥ : Submodule ℂ L) ⊤ (I.comp L.subtype) R J τ)
    (F B : ∀ e, RealFirst.{0,0,w,r,k,l,p,t,x} C W (D.Z e))
    (P : ∀ e, FirstSpectrum.{0,0,w,r,k,l,p,t,x,e,n,c,d} (F e) U O)
    (h : ∀ e, (P e).Stable) (ρ : O →ₗ[ℂ] U ⊗[ℂ] O)
    (ell : Set O) (cusp : Submodule ℂ (D.V ⊥))
    (Y₀ : O →ₗ[ℂ] H → D.V ⊥ →ₗ[ℂ] ℂ) (Y : O → H → H → D.V ⊥ →ₗ[ℂ] ℂ)
    (Y' : ∀ e, ell → H → H → D.Z e →ₗ[ℂ] ℂ) (types : Finset τ → Submodule ℂ C.Q),
    (∀ π, (∀ m, I π m 0 = 0) → π = 0) →
    (∀ t m, ∃ m', ∀ π, I π m' t = I π m 0) →
    (∀ S : Finset O, Dense {t : H | ∀ m, ∃ f, ∀ π ∈ S, I π (R f) t = I π m t}) →
    (∀ e, (P e).Fourier hU) → (∀ e, (P e).Matches I R) →
    (∀ e f, D.tr e (D.endoscopicRational f) = (F e).first f) →
    (∀ e π X v, Y₀ ((P e).transfer π) X v = (P e).Y π X (D.tr e v)) →
    (∀ π : O, ∃ q : ∀ e, (P e).A₀, (∑ e, (P e).transfer (q e)) = π) →
    (∀ π ∈ ell, ∃ q : ∀ e, (P e).A₀, (∑ e, (P e).transfer (q e)) = π ∧
      (∑ e, (P e).rho (h e) (q e)) - ρ π ∈ LinearMap.range (L.subtype.lTensor (↥U))) →
    (∀ π X, Y π 0 X = Y₀ π X) →
    (∀ π f X, Y₀ π X (D.rational f) = heightCoefficient (rhoPairing U hU I (R f) (ρ π)) X) →
    (∀ f, D.endoscopicRational f - D.rational f ∈ cusp ∧ D.B' ⊥ f - D.B ⊥ f ∈ cusp) →
    (∀ x ∈ cusp, (∀ π ∈ ell, ∀ X, Y π 0 X x = 0) → x = 0) →
    (∀ π ∈ ell, ∀ x ∈ realCompactClasses D.chart, ∀ ν X, Y π ν X x = Y π 0 X x) →
    (∀ π ∈ ell, ∀ x ∈ realCompactClasses D.chart,
      ∃ F, HeightSpectrum Γ.axis (fun X => Y π 0 X x) F ∧ ∀ z, AnalyticAt ℂ F z) →
    (∀ Ω, T.types Ω = (types Ω : Set C.Q)) → (∀ f, ∃ Ω, f ∈ types Ω) →
    (∀ e, (B e).BoundedTransfer types) → (∀ e f, D.tr e (D.B' ⊥ f) = (B e).first f) →
    (∀ (π : ell) ν X x, Y π.val ν X x = ∑ e, Y' e π ν X (D.tr e x)) →
    (∀ e s, ∀ Ω, ∃ b, ∀ f ∈ (B e).types ((B e).F.groupAt s) Ω,
      ∀ π ν, DeepContours b ν → ∀ X, chamberRead ω (Y' e π) ν X
        ((B e).S.stableTheta (B e).pst (B e).θ ((B e).F.groupAt s) f) = 0) →
    (∀ π ∈ ell, ∀ f, ∃ b, ∀ ν, DeepContours b ν → ∀ X, chamberRead ω (Y π) ν X (D.B ⊥ f) = 0) →
    (∀ π ∈ ell, ∀ Ω, ∃ N : GammaMonomial V, ↑N ⊆ Γ.exceptional ∧ ∀ f ∈ types Ω,
      HasPolarBound Γ.axis (fun X => Y π 0 X (D.B ⊥ f)) N) →
    (∀ (π : ell) e s Ω, ∃ N : Finset Γ.exceptional, ∀ f ∈ (B e).types ((B e).F.groupAt s) Ω,
      HasPolarBound Γ.axis (fun X => Y' e π 0 X ((B e).S.stableTheta (B e).pst (B e).θ
        ((B e).F.groupAt s) f)) (N.image Subtype.val)) →
    (D.endoscopicRational = D.rational ∧ D.B' ⊥ = D.B ⊥ ∧ D.c' ⊥ = D.c ⊥) ∧
    (∀ q : ∀ e, (P e).A₀, ρ (∑ e, (P e).transfer (q e)) = ∑ e, (P e).rho (h e) (q e)) ∧
    (∀ d : ∀ e, D.U e, ∑ e, (D.P e).row (d e) = realComponentSum D.O (D.transfer d)) ∧
    (∀ G : Dist A →ₗ[ℂ] Dist C, (∀ d, G (D.transfer d) = ∑ e, (D.P e).row (d e)) →
      ∀ γ ∈ LinearMap.range D.transfer, G γ = realComponentSum D.O γ)

end Langlands.Stabilization.Local.Archimedean
