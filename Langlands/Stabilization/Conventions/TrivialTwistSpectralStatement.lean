import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-! # The identity chart in the selected discrete distribution -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Conventions

open Analysis Analysis.OperatorIdeals GroupScheme Global Global.AdelicGroupPoints
  Global.RestrictionSplitCentre TraceFormula TraceFormula.L2Factorization
  TraceFormula.TwistedDiscrete TraceFormula.TwistedDiscrete.ProperLevi
  TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v w

/-- Untwist the adelic action, transfer, Fourier test and weighted trace. The choice of
identity isometry on the main space is explicit because covariance alone cannot fix a scalar. -/
def TrivialTwistSpectralStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hG A), B.θ = MulEquiv.refl _ → B.ω = 1 → B.a = 1 →
    B.U = LinearIsometryEquiv.refl ℂ _ →
    B.θa = 1 ∧ B.ξ = 1 ∧ centralDeterminant B.θa = 1 ∧
    B.action = canonicalL2RightAction F G centralSplitTorusCharacter hG ∧
    (∀ x, B.embed (B.project x) = x) ∧
    ∀ {κ : Type w} {levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) B.θ}
      {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
      [∀ l, CompleteSpace (HP l)]
      {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
      [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
      (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
        (rationalSubgroup F G) levi HP HQ),
      (∀ i : Σ l, RegularClass (levi l),
        ∃ h : ∀ x ∈ (P.RP i.1).forms, P.transferOp i x ∈ (P.RQ i).forms,
        ∀ (x : (P.RP i.1).forms) (g : AdelicGroupPoints F G),
          ((P.RQ i).eval ⟨P.transferOp i x, h x x.property⟩).val g =
            ((P.RP i.1).eval x).val (i.2.rep⁻¹ * g)) ∧
      ∀ [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
        [MeasurableSpace A] [BorelSpace A] {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
        (L : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
        (V : Finset (Global.FinitePlace F))
        {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar),
        let t := fun (p : A) (g : AdelicGroupPoints F G) =>
          (𝐞 (-⟪B.project (characterLog F G g), p⟫) : ℂ) * f g
        B.test f = t ∧ ∃ ht : ∀ p, Integrable (t p) Measure.haar,
          let tr := fun (s : Label F G hs) (p : A) =>
            operatorTrace (summandCompression (mainSpace s L V B)
              (integratedOperator Measure.haar B.norm_action B.orbit (t p) (ht p))) +
            ∑ i : Σ l, RegularClass (levi l),
              (((weylOrder (rationalSubgroup F G) (levi i.1).MF : ℝ)⁻¹ *
                |(levi i.1).det i.2.rep|⁻¹ : ℝ) : ℂ) *
              operatorTrace ((selected s L V B P).compression t ht i p)
          (∀ s p, Operators.trace s L V B P (piDisc s L V B P hf p) = tr s p) ∧
          (∀ s X, coefficient s L V B P hf X = ∫ p, (𝐞 ⟪X, p⟫ : ℂ) * tr s p) ∧
          ∀ (labels : Set (Label F G hs)) (radius : CanonicalInfinitesimalCharacter F G hs → ℝ)
            (r : ℝ), atRadius L V B P hf labels radius r =
              ∑' s : {s : Label F G hs // s ∈ labels ∧ radius s.ν = r}, ∫ p, tr s.val p

end Langlands.Stabilization.Conventions
