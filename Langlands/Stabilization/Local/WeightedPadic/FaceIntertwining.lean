import Langlands.Stabilization.Local.WeightedPadic.FaceEvaluation

/-! # Comparing standard operators by evaluation on the inner Levi -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w

/-- For a fixed outer parabolic, the two standard operators commute with normalized
Levi evaluation up to a single positive scalar, wherever both fractions are defined. -/
def FaceIntertwiningStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {P P' : SourceLevi X N} {Q Q' : SourceLevi M N}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {d : Weighted.HeightImage N.α ≃+ Γ} {τ : TemperedOmega.{u} N},
    SameComposite P L Q → SameComposite P' L Q' →
    RadicalProduct P L Q → RadicalProduct P' L Q' →
    CommonLevi P P' → CommonLevi Q Q' → P.L.chart.K = L.L.chart.K →
    (∀ y ∈ Q.L.chart.K, L.L.chart.i y ∈ L.L.chart.K) → FullLattice Γ →
    ∀ {H H' V V' : Type}
      [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
      [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
      {i : H →ₗ[ℂ] sections P d τ 0} {i' : H' →ₗ[ℂ] sections P' d τ 0}
      {j : V →ₗ[ℂ] sections Q d τ 0} {j' : V' →ₗ[ℂ] sections Q' d τ 0}
      {q : L.L.chart.K → H →ₗ[ℂ] V} {q' : L.L.chart.K → H' →ₗ[ℂ] V'}
      {K : OpenSubgroup (rationalPoints X.G)} {B : OpenSubgroup (rationalPoints M.G)}
      {m : RadicalMeasure P P'} {n : RadicalMeasure Q Q'}
      {J : IntertwinerFraction Γ H H'} {A : IntertwinerFraction Γ V V'},
      K.toSubgroup ≤ P.L.chart.K → B.toSubgroup ≤ Q.L.chart.K →
      FixedBlock P d τ K i → FixedBlock P' d τ K i' →
      FixedBlock Q d τ B j → FixedBlock Q' d τ B j' →
      FaceEvaluation L i j q → FaceEvaluation L i' j' q' →
      J.Continues P P' d τ m i i' → A.Continues Q Q' d τ n j j' →
      ∃ c : ℝ, 0 < c ∧ ∀ s : RealTorus Γ,
        laurent J.den (fun x => phase x s) ≠ 0 → laurent A.den (fun x => phase x s) ≠ 0 →
        ∀ k x, q' k (J.imaginary s x) = (c : ℂ) • A.imaginary s (q k x)

#check FaceIntertwiningStatement

end Langlands.Stabilization.Local.WeightedPadic
