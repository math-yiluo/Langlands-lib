import Langlands.Stabilization.Spectral.ProperRealization
import Langlands.Stabilization.Spectral.GeometricFamilyProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.LeviWeylCountProof
import Langlands.Stabilization.Spectral.ProperFinitenessProof
import Langlands.Stabilization.Spectral.InducingSourcesProof
import Langlands.Stabilization.Spectral.GLTwoFamilyProof
import Langlands.Stabilization.Spectral.GLTwoCoefficientProof
import Langlands.Global.ReductiveInfiniteAdelicManifold

/-! # The finite proper index and its parabolic geometry -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete LeviHeight

universe u

/-- The proper rational Levi index with the regular twisted classes and their weights. -/
theorem properRealization : ProperRealizationStatement.{u} :=
  properRealization_of geometricFamily leviHeightAction leviWeylCount properFiniteness

/-- One choice of induction data for `G` gives the finite proper index and conjugate
parabolic geometry for every geometric twist with a continuous rationally trivial
character. The compact subgroup is independent of the twist. -/
theorem properGeometry {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) :
    ∃ D : InductionData F G, D.d = hG.smoothDimension ∧ HasCommonIwasawa D ∧
      ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
        (B : Datum hG A), IsGeometricTwist B.θ → Continuous B.ω →
        (∀ x ∈ rationalSubgroup F G, B.ω x = 1) →
        ∃ (κ : Type) (R : ProperFamily D B κ), Finite κ ∧
          (∀ l, Finite (RegularClass (R.levi l))) ∧
          ∃ hp : ∀ l, (R.levi l).IsProper, (R.geometry hp).Conjugate := by
  obtain ⟨D, hd, hI⟩ := inducingSources.1 hG hG.smoothDimension_spec
  refine ⟨D, hd, hI, ?_⟩
  intro A _ _ _ B hθ hω hr
  obtain ⟨κ, R, hκ, h⟩ := properRealization (B := B) hI hθ hω hr
  exact ⟨κ, R, hκ, fun l => (h l).2.2.1, fun l => (h l).1, R.geometry_conjugate _⟩

local notation "Γ" => rationalSubgroup ℚ GLTwo.G
local notation "w" => GLTwoTransfer.exchange

/-- For both the identity and the pinned inverse transpose, the exchange gives
the sole regular class of the measured diagonal family. -/
theorem glTwoProperRealization :
    ∃ b : GLTwoBorels, ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [FiniteDimensional ℝ A] (B : Datum b.D.hG A), B.ω = 1 →
      (B.θ = MulEquiv.refl _ ∨ B.θ = GLTwoTransfer.pinned) →
      ∃ R : ProperFamily b.D B Unit,
        let L := R.levi ()
        L.MF = parabolicLeviRationalImage ℚ b.X.p b.X.l ∧
        L.UP = parabolicUnipotentImage ℚ b.X.p b.X.iU ∧
        L.IsProper ∧ weylOrder Γ L.MF = 2 ∧ 1 ∈ twistedNormalizer Γ L.MF B.θ ∧
        L.det 1 = 0 ∧ ∃ hw : w ∈ twistedNormalizer Γ L.MF B.θ,
          let q : TwistedClass Γ L.MF B.θ := ⟦⟨w, hw⟩⟧
          L.classDet q = -2 ∧ (∀ r : RegularClass L, r.val = q) ∧ L.coefficient q = 1 / 4 := by
  obtain ⟨b, hL, -, hn, hb⟩ := glTwoFamily.{u}
  refine ⟨b, ?_⟩
  intro A _ _ _ B hω hθ
  obtain ⟨R, hM, hU⟩ := hb B hω hθ
  refine ⟨R, hM, hU, glTwoCoefficient leviHeightAction b (R.P ()) B.θ R.geometric hθ hM ?_ ?_⟩
  · exact hM ▸ hL
  · simp only [← hM] at hn
    exact hn

end Langlands.Stabilization.Spectral
