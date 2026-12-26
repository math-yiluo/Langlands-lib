import Langlands.Stabilization.Spectral.GeometricFamily
import Langlands.Stabilization.Spectral.ProperFiniteness
import Langlands.Stabilization.Spectral.ProperCoefficientProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTerms

/-! # Realization of the proper Levi index for a geometric twist -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete LeviHeight LeviWeyl

universe u w

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)

/-- The geometric input of the standard proper terms for the twisted datum `B`: the
parabolics `P` and `u.P` of the family, its Levi and radical images, the transports,
the character `ω` of `B` and the extension `ξ` of the split central character. -/
def geometry (hp : ∀ l, (R.levi l).IsProper) :
    StandardTermsGeometry D B.θ B.ω B.ξ R.levi where
  proper := hp
  M := R.M
  P := R.P
  Q := R.Q
  leviImage _ := rfl
  radical _ := rfl
  transport := R.transport
  trivial_ω := R.trivial
  rational_ω := R.rational
  continuous_ω := R.continuous
  continuous_ξ := B.continuous_ξ
  trivial_ξ := B.normOne
  central i := transform (D := D) i.2.rep

/-- The radicals of the transported parabolics are the transported radicals. -/
theorem geometry_conjugate (hp : ∀ l, (R.levi l).IsProper) : (R.geometry hp).Conjugate :=
  R.conjugate

/-- The height criterion makes every Levi of the family proper. -/
theorem isProper (h : LeviHeightActionStatement) (l : κ) : (R.levi l).IsProper :=
  ((h (R.P l) B.θ R.geometric).1).mpr (R.proper l)

end ProperFamily

/-- **Realization of the proper Levi index.** For a connected reductive group with
common induction data and a geometric twisted datum whose character is continuous and
trivial on the rational points, there is a proper family over a finite index set. For
each Levi `M` of the family, `M` is proper, the rational Weyl group `W(M)` and the set
of regular classes are finite, and every rational conjugate of `M` containing the fixed
minimal Levi lies in one orbit of the rational normalizer of the maximal split torus.
For each element `d` of the twisted normalizer, `u = dθ` acts on the heights `𝔞_M` by a
unique compatible linear map, the fixed split heights of the twisted group are the
`u`-fixed vectors of `𝔞_G`, regularity in the sense of Mœglin–Waldspurger is the
nonvanishing of `det(u - 1 | 𝔞_M/𝔞_G)`, and for regular `u` the coefficient
`w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹` is positive and equals the number of semistandard
conjugates of `M` times Arthur's weight `|W₀ᴹ| |W₀ᴳ|⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹`. -/
def ProperRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A},
    HasCommonIwasawa D → IsGeometricTwist B.θ → Continuous B.ω →
    (∀ x ∈ rationalSubgroup F G, B.ω x = 1) →
    ∃ (κ : Type) (R : ProperFamily D B κ), Finite κ ∧ ∀ l,
      (R.levi l).IsProper ∧ Finite (WeylGroup (rationalSubgroup F G) (R.levi l).MF) ∧
      Finite (RegularClass (R.levi l)) ∧ CoversConjugates (R.P l) ∧
      ∀ d (hd : d ∈ twistedNormalizer (rationalSubgroup F G) (R.levi l).MF B.θ),
        (∃! E, IsAction (R.P l) B.θ d E) ∧
        twistedCentralHeights (R.P l) B.θ =
          centralHeights (R.P l) ⊓ LinearMap.ker (action (R.P l) B.θ d - 1) ∧
        (IsMWRegular (R.P l) B.θ d ↔ (R.levi l).det d ≠ 0) ∧
        ((R.levi l).det d ≠ 0 →
          (R.levi l).coefficient (Quotient.mk _ ⟨d, hd⟩) = mwWeight (R.P l) B.θ d ∧
          0 < mwWeight (R.P l) B.θ d ∧
          mwWeight (R.P l) B.θ d = (orbitSize (R.P l) : ℝ) * arthurWeight (R.P l) B.θ d)

/-- The realization follows from the existence of the proper family, the height action,
the rational Weyl count and the finiteness of the indices. -/
theorem properRealization_of (hG : GeometricFamilyStatement.{u})
    (hH : LeviHeightActionStatement) (hW : LeviWeylCountStatement)
    (hF : ProperFinitenessStatement.{u, 0}) : ProperRealizationStatement.{u} := by
  intro F _ _ G _ _ _ A _ _ _ D B hI hθ hω hr
  obtain ⟨κ, ⟨R⟩⟩ := hG hI hθ hω hr
  refine ⟨κ, R, (hF R).1, fun l => ?_⟩
  have hl := hH (R.P l) B.θ R.geometric
  have hn : normalizerOrder (R.P l) ≠ 0 := by
    intro h
    have hh := (hW (R.P l)).2
    rw [h, mul_zero] at hh
    exact (Nat.ne_of_gt (show 0 < ambientOrder (R.P l) from Nat.card_pos)) hh
  refine ⟨hl.1.mpr (R.proper l), Nat.finite_of_card_ne_zero hn, (hF R).2 hW l,
    (hW (R.P l)).1, fun d hd => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := hl.2 d hd
  refine ⟨h1, h3, h4, fun hdet => ?_⟩
  let q : RegularClass (R.levi l) := ⟨Quotient.mk _ ⟨d, hd⟩, hdet⟩
  obtain ⟨hc, hpos⟩ := properCoefficient (R.P l) B.θ q ⟨d, hd⟩ rfl
  exact ⟨hc, (hpos hW).1, (hpos hW).2⟩

end Langlands.Stabilization.Spectral
