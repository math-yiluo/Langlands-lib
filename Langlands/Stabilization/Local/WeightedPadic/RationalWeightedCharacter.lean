import Langlands.Stabilization.Local.WeightedPadic.BlockRegularity
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomial
import Langlands.Stabilization.Local.WeightedPadic.RationalPhi

/-! # The weighted character on the rational twisted group -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis Schwartz
open TraceFormula.Ordinary.WeightedCharacter WeightedReal JacquetLanglands
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)

namespace RationalChambers

abbrev Space := sections C.baseChart e τ 0

/-- The weight acts on every open fixed space by its continued value. -/
def IsWeight (W : RealTorus Λ → Module.End ℂ (C.Space τ)) : Prop :=
  ∀ N D S, C.IsWeightBlock τ N D S → ∀ s (x : D.H), W s (D.incl x) = D.incl (D.weight s x)

/-- Trace of the weight times the compactly integrated twisted induced action. -/
def IsWeightedFamily (J : RationalFamily.{u} X M Λ) : Prop :=
  ∀ τ, ∃ R₀ P W, SameRestriction C.baseChart e τ R₀ ∧ Induces C.baseChart e τ R₀ P ∧
    C.IsWeight τ W ∧ J τ = P.weightedCharacter X.D.dg W

/-- Choose the uniquely characterized family of distributions. -/
def weightedFamily (h : ∃! J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J) :
    RationalFamily.{u} X M Λ := h.exists.choose

/-- Convergence to the weight on each block and the ordinary trace specialization. -/
def WeightLaws (W : RealTorus Λ → Module.End ℂ (C.Space τ)) : Prop :=
  (∀ N D S, C.IsWeightBlock τ N D S → ∀ s ∈ S,
    Tendsto (BanachWeight.weightedSum R a (RegularWeight.chamber a (D.J s) (D.opp s)))
      (𝓝[BanachWeight.regular R a] 0) (𝓝 (D.weight s))) ∧
  ∀ R₀ P, SameRestriction C.baseChart e τ R₀ → Induces C.baseChart e τ R₀ P →
    (∀ s f, P.weightedCharacter X.D.dg W s f = FiniteRankEnd.trace
      ⟨(W s).comp (P.integrated X.D.dg s f).val, (P.integrated X.D.dg s f).property.comp_left _⟩) ∧
    (X.α = Iso.refl _ → M.α = Iso.refl _ → L.L.z = 1 → (∀ g, X.D.ω g = 1) → τ.A = 1 →
      ∀ s, P.origin s = 1 ∧ ∀ f,
        let T := Character.finiteRankIntegratedAction X.D.dg (P.ρ s) (P.admissible s) f
        P.weightedCharacter X.D.dg W s f = FiniteRankEnd.trace
          ⟨(W s).comp T.val, T.property.comp_left _⟩)

/-- Smoothness, Fourier expansion and support on the projected height. -/
def CharacterLaws (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (J : RationalFamily.{u} X M Λ) : Prop :=
  (∀ τ f, TorusSmooth (fun s => J τ s f) ∧ Continuous (fun s => J τ s f)) ∧
  (∀ {A : Type w} [AddCommGroup A] [Module ℝ A] {Γ : AddSubgroup A}
    (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ),
    FullLattice Γ → DualProjection (projectLinear L e g) pull →
    ∀ τ, CentralEquivariant (basedAmbient L g) pull (J τ)) ∧
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] τ f,
    let c := fun x => rationalCoefficient e σ J τ (e.symm x) f
    RapidlyDecreasing c ∧ (∀ s, Summable fun x => phase x s * c x) ∧
    (∀ s, series c s = J τ s f) ∧
    ∀ y, Integrable (fun s => phase (-e y) s * J τ s f) σ ∧
      ∀ b, rationalCoefficient e σ J τ y ((Weighted.twistedHeight X.α).compactCut b f) =
        b (Weighted.leviHeight L.L y) * rationalCoefficient e σ J τ y f

end RationalChambers

/-- Construct the weighted operators and characters in a given chamber system. -/
def RationalWeightedCharacterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → AdmissibleCharacter X →
    (∀ τ : TemperedOmega.{u} M, (∃! W, C.IsWeight τ W) ∧
      ∀ W, C.IsWeight τ W → C.WeightLaws τ W) ∧
    (∃! J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J) ∧
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      RationalChambers.CharacterLaws.{u,v,w} L e J

end Langlands.Stabilization.Local.WeightedPadic
