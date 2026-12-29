import Langlands.Stabilization.Local.Archimedean.RealSingleGeometry
import Langlands.Stabilization.Local.Archimedean.RealFirstSpectrum
import Langlands.Stabilization.Local.Archimedean.RealSpectralComparison

/-! # Comparison for one relevant elliptic Levi datum (MW IX.6.11, IX.7.5) -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedReal
open scoped SchwartzMap TensorProduct

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

universe w r k l p z x b y e v j d t m n c

/-- IX.6.11(A)–(C) for a proper Levi in the quasisplit inner case, with
geometric and spectral inputs at one datum. -/
def RealSingleComparisonStatement : Prop :=
  RealSingleGeometryStatement.{w,r,k,l,p,z,x,b,y} →
  RealFirstSpectrumStatement.{0,0,w,r,k,l,p,z,x,e,n,c,d,m,n} →
  RealSpectralComparisonStatement.{e,v,j,d,0,t,m,n,z} →
  RealIntegralLinkStatement → RealFirstComparisonStatement.{w,r,k,l,p,z,x,b,y} →
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} →
  StableFourierComparisonStatement.{e,v,j,d,0,m,t} → GammaOneStatement →
  GammaContinuationStatement.{e,v,j} → GammaOneSeparationStatement.{v,j} →
  SigmaStabilityStatement.{v,j,e,d,0,t} → ChamberCancellationStatement.{e,0,0,0,0,0,0} →
  ∀ {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (D : RealSingle.{w,r,k,l,p,z,x} C W Z)
    (fin compact : Submodule ℂ Z), D.O.N.Bounded → RealSingle.OrbitalData.{w,r,k,l,p,z,x,b,y} D →
    RealSingle.ThetaData.{w,r,k,l,p,z,x,b,y} D → D.Matches → D.Detects fin compact →
    (∀ f, D.F.first f - D.compactTheta f ∈ fin) →
  ∀ {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    (ω : parabolics Φ a → a → ℝ), Chamber.IsPartition ω →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {U : Submodule ℂ (a → ℂ)} (Γ : GammaPresentation U V)
      (hU : ∀ u : U, Function.HasTemperateGrowth u.val)
      {O : Type d} [AddCommGroup O] [Module ℂ O] (L : Submodule ℂ O)
      {M : Type m} [AddCommGroup M] [Module ℂ M]
      (I : O →ₗ[ℂ] M →ₗ[ℂ] 𝓢(a, ℂ)) (R : C.Q →ₗ[ℂ] M) {J : Type j} {τ : Type t}
      (T : EllipticTests Γ (⊥ : Submodule ℂ L) ⊤ (I.comp L.subtype) R J τ)
      (P : FirstSpectrum.{0,0,w,r,k,l,p,z,x,e,n,c,d} D.Q U O) (h : P.Stable)
      (ell : Set P.A₀) (ρ : O →ₗ[ℂ] U ⊗[ℂ] O)
      (cusp : Submodule ℂ Z) (Y : P.A₀ → a → a → Z →ₗ[ℂ] ℂ),
      P.Fourier hU → P.Matches I R → (∀ π X, Y π 0 X = P.Y π X) →
      (∀ f, D.Q.first f - D.rationalTheta f ∈ cusp ∧ D.B.first f - D.compactRational f ∈ cusp) →
      (∀ x ∈ cusp, (∀ π ∈ ell, ∀ X, Y π 0 X x = 0) → x = 0) →
      (∀ π ∈ ell, ∀ x ∈ compact, ∀ ν X, Y π ν X x = Y π 0 X x) →
      (∀ π ∈ ell, ∀ x ∈ compact,
        ∃ F, HeightSpectrum Γ.axis (fun X => Y π 0 X x) F ∧ ∀ z, AnalyticAt ℂ F z) →
      (∀ π ∈ ell, ∀ f, ∃ h : ℝ, ∀ ν, DeepContours h ν → ∀ X,
        chamberRead ω (Y π) ν X (D.compactRational f) = 0) →
      (∀ s π, π ∈ ell → ∀ g, ∃ h : ℝ, ∀ ν, DeepContours h ν → ∀ X, chamberRead ω (Y π) ν X
        (D.B.S.stableTheta D.B.pst D.B.θ (D.B.F.groupAt s) g) = 0) →
      (∀ b ∈ ({D.compactRational, D.B.first} : Set (C.Q →ₗ[ℂ] Z)), ∀ π ∈ ell,
        ∀ Ω, ∃ H : GammaMonomial V, ↑H ⊆ Γ.exceptional ∧ ∀ f ∈ T.types Ω,
          ∃ F, HeightSpectrum Γ.axis (fun X => Y π 0 X (b f)) F ∧
            ∀ z, (∀ h ∈ H, h.1 z + h.2 ≠ 0) → AnalyticAt ℂ F z) →
      (∀ π f X, P.Y π X (D.rationalTheta f) =
        heightCoefficient (rhoPairing U hU I (R f) (ρ (P.transfer π))) X) →
      (∀ π ∈ ell, P.rho h π - ρ (P.transfer π) ∈ LinearMap.range (L.subtype.lTensor (↥U))) →
      Function.Injective (rhoHeights U hU I R) →
      (D.Q.first = D.rationalTheta ∧ D.B.first = D.compactRational ∧ D.F.first = D.compactTheta) ∧
      (∀ δ ∈ D.regular, D.P.row δ = D.integral δ) ∧
      P.rho h = ρ.comp P.transfer

end Langlands.Stabilization.Local.Archimedean
