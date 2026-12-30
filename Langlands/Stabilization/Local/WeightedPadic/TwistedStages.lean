import Langlands.Stabilization.Local.WeightedPadic.RationalDescent

/-! # Evaluation at the identity for induction in stages -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}

/-- The scalar in the action of a twisted point, with the right coordinate equal to one. -/
def twistedFactor (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (s : RealTorus Λ) (m : rationalPoints M.G) : ℂ :=
  (L.L.chart.root m : ℂ) * phase (e ((Weighted.twistedHeight M.α).height m)) s

/-- Scalar conditions for transitivity, including the twisted origin. -/
structure StageNormalization (P : SourceLevi X N) (L : SourceLevi X M) (Q : SourceLevi M N)
    (e : Weighted.HeightImage M.α ≃+ Λ) (d : Weighted.HeightImage N.α ≃+ Γ)
    (s : RealTorus Λ) (ν «μ» : RealTorus Γ) : Prop where
  one : inducingFactor L e s 1 = 1
  mul : ∀ x y, inducingFactor L e s (x * y) = inducingFactor L e s x * inducingFactor L e s y
  composite : ∀ n (u : Q.L.chart.U),
    inducingFactor L e s (Q.L.chart.i n * u.val) * inducingFactor Q d ν n = inducingFactor P d «μ» n
  origin : twistedFactor L e s (Q.L.chart.j 1) * twistedFactor Q d ν 1 = twistedFactor P d «μ» 1

/-- Identification of the inducing space with sections for the inner induction. -/
structure InnerModel (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ)
    (τ : TemperedOmega.{u} N) (ν : RealTorus Γ) (π : TemperedOmega.{u} M) where
  T : π.π ≃ₗ[ℂ] sections Q d τ ν
  translate : ∀ m v y, (T (π.π.representation m v)).val y = (T v).val (y * m)
  twisted : ∀ v, (T (π.π.representation (Q.L.chart.j 1) (π.A v))).val 1 =
    twistedFactor Q d ν 1 • τ.A ((T v).val 1)

/-- Transitivity of the normalized actions on the given compact models. -/
def TwistedStagesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {s : RealTorus Λ} {ν «μ» : RealTorus Γ} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
    (B : InnerModel Q d τ ν π), SameComposite P L Q → RadicalProduct P L Q →
    StageNormalization P L Q e d s ν «μ» →
    ∀ R₁ I₁ R₂ I₂, Induces L e π R₁ I₁ → Induces P d τ R₂ I₂ →
      ∃ A : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0,
        (∀ f x, (R₂ «μ» (A f)).val x = (B.T ((R₁ s f).val x)).val 1) ∧
        (∀ g f, A (I₁.ρ s g f) = I₂.ρ «μ» g (A f)) ∧
        (∀ f, A (I₁.origin s f) = I₂.origin «μ» (A f)) ∧
        ∀ h : SchwartzBruhat (rationalPoints X.G), (I₂.integrated X.D.dg «μ» h).val =
          A.toLinearMap.comp ((I₁.integrated X.D.dg s h).val.comp A.symm.toLinearMap)

#check TwistedStagesStatement

end Langlands.Stabilization.Local.WeightedPadic
