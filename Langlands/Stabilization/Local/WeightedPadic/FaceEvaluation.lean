import Langlands.Stabilization.Local.WeightedPadic.TwistedStages

/-! # Evaluation on a Levi face in a compact model -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w

/-- Inverse outer normalization followed by restriction to a translate of the Levi. -/
def FaceEvaluation {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
    {P : SourceLevi X N} (L : SourceLevi X M) {Q : SourceLevi M N}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {d : Weighted.HeightImage N.α ≃+ Γ} {τ : TemperedOmega.{u} N}
    {H V : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (i : H →ₗ[ℂ] sections P d τ 0) (j : V →ₗ[ℂ] sections Q d τ 0)
    (q : L.L.chart.K → H →ₗ[ℂ] V) : Prop :=
  ∀ k x y, (j (q k x)).val y = ((L.L.chart.root y : ℂ) / (L.L.chart.root 1 : ℂ))⁻¹ •
    (i x).val (L.L.chart.i y * k.val)

/-- Uniform evaluation on full fixed spaces, and trace compatibility at every
unitary parameter for operators which commute with evaluation. -/
def FaceEvaluationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    (L : SourceLevi X M) (f : SchwartzBruhat (rationalPoints X.G)),
    ∃ J : OpenSubgroup (rationalPoints X.G), ∀ K : OpenSubgroup (rationalPoints X.G),
    ∃ J' : OpenSubgroup (rationalPoints M.G), ∀ K' : OpenSubgroup (rationalPoints M.G), K' ≤ J' →
    ∀ {P : SourceLevi X N} {Q : SourceLevi M N}
      {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
      (d : Weighted.HeightImage N.α ≃+ Γ) (τ : TemperedOmega.{u} N),
    SameComposite P L Q → RadicalProduct P L Q →
    ∀ {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (i : H →ₗ[ℂ] sections P d τ 0) (j : V →ₗ[ℂ] sections Q d τ 0),
    FixedBlock P d τ K i → FixedBlock Q d τ K' j →
    ∃ q, FaceEvaluation L i j q ∧
      (K ≤ J → K.toSubgroup ≤ P.L.chart.K → P.L.chart.K = L.L.chart.K →
      (∀ y ∈ Q.L.chart.K, L.L.chart.i y ∈ L.L.chart.K) →
      FullLattice Γ → AdmissibleCharacter X → AdmissibleCharacter M →
      ∀ (s : RealTorus Γ) (g : SchwartzBruhat (rationalPoints M.G)),
      (∀ y, g y = L.L.chart.constant X.D.ω f y) →
      ∀ (U : sections P d τ 0 →ₗ[ℂ] H) (W : sections Q d τ 0 →ₗ[ℂ] V),
      (∀ R I, SameRestriction P d τ R → Induces P d τ R I →
        (I.integrated X.D.dg s f).val = i.comp U) →
      (∀ R I, SameRestriction Q d τ R → Induces Q d τ R I →
        (I.integrated M.D.dg s g).val = j.comp W) →
      ∀ (T : Module.End ℂ H) (T' : Module.End ℂ V), (∀ k x, q k (T x) = T' (q k x)) →
        LinearMap.trace ℂ H (T.comp (U.comp i)) = LinearMap.trace ℂ V (T'.comp (W.comp j)))

#check FaceEvaluation
#check FaceEvaluationStatement

end Langlands.Stabilization.Local.WeightedPadic
