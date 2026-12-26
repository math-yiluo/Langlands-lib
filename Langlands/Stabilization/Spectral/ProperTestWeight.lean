import Langlands.Stabilization.Spectral.CentralHeightEmbedding
import Langlands.Stabilization.Spectral.GLTwoFamilyProof
import Langlands.Stabilization.Spectral.GLTwoCoefficientProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.PinnedDatum

/-! # The scalar of a proper term after normalization of the test -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula.TwistedDiscrete
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete LeviHeight

universe u w

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)

/-- The real scalar multiplying the Fourier character and the original test
after expanding the product of the class coefficient with `Datum.test`. -/
def testWeight (i : R.Pair) : ℝ :=
  (R.levi i.1).coefficient i.2.val * (centralDeterminant B.θa)⁻¹

/-- The central factor in `testWeight` comes from the normalized test. -/
theorem testWeight_mul (i : R.Pair) (f : AdelicGroupPoints F G → ℂ) (p : A)
    (g : AdelicGroupPoints F G) :
    ((R.levi i.1).coefficient i.2.val : ℂ) * B.test f p g =
      (R.testWeight i : ℂ) * (𝐞 (-⟪B.height g, p⟫) : ℂ) * f g := by
  rw [testWeight, Datum.test_apply]
  push_cast
  simp only [mul_assoc]

/-- The same scalar from any representative, using the determinant modulo the
fixed heights of the twisted group. -/
theorem testWeight_eq (i : R.Pair)
    (d : twistedNormalizer (rationalSubgroup F G) (R.levi i.1).MF B.θ)
    (hd : ⟦d⟧ = i.2.val) :
    R.testWeight i = (weylOrder (rationalSubgroup F G) (R.levi i.1).MF : ℝ)⁻¹ *
      |fullDet (R.P i.1) B R.geometric d|⁻¹ := by
  rw [testWeight, ← hd, LeviDatum.coefficient, LeviDatum.classDet_mk, abs_fullDet, mul_inv]
  ring

end ProperFamily

section Two

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {hG : IsConnectedReductive GLTwo.G} (B : Datum hG A)

private theorem central_action (T : Module.End ℝ (RealCharacterDual ℚ GLTwo.G))
    (h : ∀ g, characterLog ℚ GLTwo.G (B.θ g) = T (characterLog ℚ GLTwo.G g)) :
    B.θa = T := by
  ext1 v
  obtain ⟨z, hz⟩ := (positiveCentreLogEquiv ℚ GLTwo.G hG).surjective (Multiplicative.ofAdd v)
  rw [positiveCentreLogEquiv_apply] at hz
  change characterLog ℚ GLTwo.G z.val = v at hz
  rw [← hz, ← B.log_θ, h]

/-- On the ambient character dual of the pinned group the central determinant
is two, independently of the remaining choices in the normalized datum. -/
theorem centralDeterminant_pinned (h : B.θ = GLTwoTransfer.pinned) :
    centralDeterminant B.θa = 2 := by
  have ht : B.θa = -1 := by
    apply central_action B
    intro g
    rw [h]
    exact Pinned.theta_log ℚ 2 (by decide) g
  rw [ht]
  exact Pinned.determinant ℚ 2 (by decide)

end Two

/-- The unique proper pair for the measured diagonal family is represented by
the exchange. Its scalar against the original test is `1/4` in the identity
case and `1/8` in the pinned case. -/
theorem glTwoTestWeight :
    ∃ b : GLTwoBorels, ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [FiniteDimensional ℝ A] (B : Datum b.D.hG A), B.ω = 1 →
      (B.θ = MulEquiv.refl _ ∨ B.θ = GLTwoTransfer.pinned) →
      ∃ (R : ProperFamily b.D B Unit) (i : R.Pair),
        (R.levi i.1).MF = parabolicLeviRationalImage ℚ b.X.p b.X.l ∧
        (R.levi i.1).UP = parabolicUnipotentImage ℚ b.X.p b.X.iU ∧
        (∀ j : R.Pair, j = i) ∧
        (∃ hw : GLTwoTransfer.exchange ∈ twistedNormalizer (rationalSubgroup ℚ GLTwo.G)
            (R.levi i.1).MF B.θ, i.2.val = ⟦⟨GLTwoTransfer.exchange, hw⟩⟧) ∧
        (B.θ = MulEquiv.refl _ → R.testWeight i = 1 / 4) ∧
        (B.θ = GLTwoTransfer.pinned → R.testWeight i = 1 / 8) := by
  obtain ⟨b, hL, -, hn, hb⟩ := glTwoFamily.{u}
  refine ⟨b, ?_⟩
  intro A _ _ _ B hω hθ
  obtain ⟨R, hM, hU⟩ := hb B hω hθ
  simp only [← hM] at hn
  obtain ⟨-, -, -, -, hw, hd, hu, hc⟩ :=
    glTwoCoefficient leviHeightAction b (R.P ()) B.θ R.geometric hθ hM (hM ▸ hL) hn
  let q : RegularClass (R.levi ()) :=
    ⟨⟦⟨GLTwoTransfer.exchange, hw⟩⟧, by rw [hd]; norm_num⟩
  refine ⟨R, ⟨(), q⟩, hM, hU, ?_, ⟨hw, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨⟩, r⟩
    exact congrArg (Sigma.mk ()) (Subtype.ext (hu r) : r = q)
  · intro h
    have ht : B.θa = 1 := central_action B 1 (fun g => by rw [h]; rfl)
    change (R.levi ()).coefficient q.val * (centralDeterminant B.θa)⁻¹ = _
    rw [ht, centralDeterminant_one, inv_one, mul_one]
    exact hc
  · intro h
    change (R.levi ()).coefficient q.val * (centralDeterminant B.θa)⁻¹ = _
    rw [centralDeterminant_pinned B h, show (R.levi ()).coefficient q.val = 1 / 4 from hc]
    norm_num

end Langlands.Stabilization.Spectral
