import Langlands.Representation.RealReductive.TwistedOrbitalProfileVanishingStatement
import Langlands.Representation.RealReductive.CasimirProfileDivisionProof
import Langlands.Representation.RealReductive.KFiniteMultiplierEnvelopingProof
import Langlands.Representation.RealReductive.TwistedOrbitalMultiplierCocentreProof
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Proof of orbital vanishing at a Casimir transform zero -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Manifold ContDiff

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Divide the multiplier transform by the linear factor and apply the cocentre identity. -/
theorem twistedOrbitalProfileVanishing (R : RealReductiveGroup 𝔸 G) :
    TwistedOrbitalProfileVanishingStatement R := by
  intro θ hθ δ hClosed ν hν hRight Ω w M hConv hCasimir h hDensity a b ha hb hComm α hZero
  obtain ⟨β, -, hβ⟩ := casimirProfileDivision α w hZero
  have hDeriv := kFiniteMultiplierEnveloping R (M β) (fun a b => (hConv β b a).1)
    h hDensity Ω.val a b ha hb
  have hRegularized : (M α a : G → ℂ) = (M β (b - w • a) : G → ℂ) := by
    rw [hCasimir β α (fun χ => hβ (χ Ω)) a, ← hDeriv, map_sub, map_smul]
    rfl
  rw [hRegularized]
  exact twistedOrbitalMultiplierCocentre R θ hθ δ hClosed ν hν hRight (M β) (hConv β)
    (b - w • a) hComm

/-- Subtracting two profiles at the same transform value leaves the orbital integral
unchanged when every profile vanishing at that value has zero orbital integral. -/
theorem twistedOrbitalIntegral_eq_of_profile_transform
    (R : RealReductiveGroup 𝔸 G) (θ : R.SmoothKAutomorphism) (δ : G)
    (hClosed : IsClosed (twistedClass (⊤ : Subgroup G) θ.toMulEquiv δ))
    [m : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ))]
    [hBorel : BorelSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)))
    [hFinite : IsFiniteMeasureOnCompacts ν] (f : CasimirMultiplier → R.biKFiniteTestFunctions)
    (hSub : ∀ α β, ∃ γ : CasimirMultiplier,
      (∀ z, γ.transform z = α.transform z - β.transform z) ∧
        (f γ : G → ℂ) = (f α : G → ℂ) - (f β : G → ℂ))
    (w : ℂ) (hZero : ∀ α, α.transform w = 0 →
      twistedOrbitalIntegral θ.toMulEquiv δ ν (f α) = 0)
    (α β : CasimirMultiplier) (hEq : α.transform w = β.transform w) :
    twistedOrbitalIntegral θ.toMulEquiv δ ν (f α) =
      twistedOrbitalIntegral θ.toMulEquiv δ ν (f β) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have : T2Space G := R.isEmbedding.t2Space
  have : SecondCountableTopology G := R.secondCountableTopology
  let := R.expChartedSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let e : G ≃ₜ* G := ⟨θ.toMulEquiv, θ.toHomeomorph.continuous, θ.toHomeomorph.symm.continuous⟩
  have hOrbit : IsClosed (TwistedOrbit e δ) := by
    change IsClosed (Set.range (fun x : G => twistedConj θ.toMulEquiv x δ))
    convert hClosed using 1
    ext g
    simp [mem_twistedClass, twistedConj]
  have hInt (η : CasimirMultiplier) :
      Integrable (twistedOrbitFunction θ.toMulEquiv δ (f η : G → ℂ)) ν := by
    obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp (f η).property.1
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ e δ _ _ _ _ hOrbit
      m hBorel ν hFinite (f η) hSmooth.continuous hCompact
  obtain ⟨γ, hTransform, hDiff⟩ := hSub α β
  have hγ := hZero γ ((hTransform w).trans (sub_eq_zero.mpr hEq))
  rw [hDiff, twistedOrbitalIntegral] at hγ
  have hOrbitDiff : twistedOrbitFunction θ.toMulEquiv δ
      ((f α : G → ℂ) - (f β : G → ℂ)) =
      twistedOrbitFunction θ.toMulEquiv δ (f α : G → ℂ) -
        twistedOrbitFunction θ.toMulEquiv δ (f β : G → ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  rw [hOrbitDiff] at hγ
  simp only [Pi.sub_apply, integral_sub (hInt α) (hInt β)] at hγ
  exact sub_eq_zero.mp hγ

end Langlands.RealReductive
