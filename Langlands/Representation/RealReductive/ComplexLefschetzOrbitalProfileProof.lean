import Langlands.Representation.RealReductive.CasimirMultiplierSubtractionProof
import Langlands.Representation.RealReductive.ComplexLefschetzOrbitalProfileStatement
import Langlands.Representation.RealReductive.ComplexTwistedOrbitalSupportProof
import Langlands.Representation.RealReductive.TwistedOrbitalProfileVanishingProof
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed

/-! # Dependence of regular twisted orbital integrals on a Casimir profile -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.QuotientIntegration Langlands.Shimura Langlands.Shimura.ClozelRealPlace
  Langlands.TraceFormula MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

universe w

/-- The defining matrices form a faithful continuous representation respecting the
compact adjoint. Reindexing lets the matrix representation be used in any universe. -/
theorem complexMatrixStarWitness (n : ℕ) :
    ∃ (ι : Type w) (hFin : Fintype ι) (hEq : DecidableEq ι),
      letI := hFin
      letI := hEq
      ∃ ρ : ComplexGroup n →* Matrix ι ι ℂ,
        Continuous ρ ∧ Function.Injective ρ ∧
          ∀ g, ρ ((compactInvolution n).units g) = star (ρ g) := by
  let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  let m : ComplexGroup n →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := matrixOf
      map_one' := rfl
      map_mul' _ _ := rfl }
  refine ⟨ULift.{w} (Fin n), inferInstance, inferInstance, E.toMonoidHom.comp m, ?_, ?_, ?_⟩
  · exact ClozelRealPlace.continuous_matrixOf.matrix_reindex e e
  · intro g h hEq
    apply Units.ext
    funext u
    cases u
    exact E.injective hEq
  · intro g
    ext i j
    change (compactInvolution n) (g : MatrixAlgebra n) () (e.symm i) (e.symm j) =
      star (matrixOf g (e.symm j) (e.symm i))
    rw [compactInvolution_apply_eq_star]
    rfl

set_option maxHeartbeats 600000 in
/-- Equality of transform values gives equality of regular orbital integrals for every
locally finite right-invariant quotient measure. -/
theorem complexLefschetzOrbitalIntegral_eq_of_profile (n : ℕ)
    [MeasurableSpace (⊤ : Subgroup (ComplexGroup n))]
    [BorelSpace (⊤ : Subgroup (ComplexGroup n))]
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hCenter : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint k.val z = z)
    (τ : R.SmoothKAutomorphism) (hτ : τ.toMulEquiv = σ.inverseUnits)
    (hτinv : Function.Involutive τ.toMulEquiv)
    (μ : Measure (⊤ : Subgroup (ComplexGroup n))) (hμ : μ.IsHaarMeasure)
    (Ω : R.envelopingCenter) (w₀ : ℂ)
    (M : CasimirMultiplier → R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions)
    (hConv : ∀ α a b, (M α (a * b) : ComplexGroup n → ℂ) = R.leftConvolution a (M α b) ∧
      (M α (b * a) : ComplexGroup n → ℂ) = R.rightConvolution (M α b) a)
    (hCasimir : ∀ β α : CasimirMultiplier,
      (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        α.transform (χ Ω) = (χ Ω - w₀) * β.transform (χ Ω)) →
      ∀ a, (M α a : ComplexGroup n → ℂ) =
        R.leftConvolution (R.envelopingTestAction Ω.val) (M β a) - w₀ • (M β a : ComplexGroup n → ℂ))
    (h : ComplexGroup n → ℂ) (hh : R.IsKFiniteDensity h)
    (a b : R.kFiniteDistributionAlgebra)
    (ha : a.val = R.densityOperator h) (hb : b.val = R.envelopingTestAction Ω.val * a.val)
    (hComm : b - w₀ • a ∈ Langlands.twistedCommutatorSubgroup R.kFiniteDistributionAlgebra
      τ.distributionTransport)
    (hScalar : ∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)),
      IsAdmissibleLC V.action R.maximalCompact →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ α (T : V.Space →L[ℂ] V.Space),
          HasIntegratedOperator V.action ⊤ μ (M α a : ComplexGroup n → ℂ) T →
          ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
            R.IsDistributionActionValue V.action a.val (x : V.toFrechet.Space) y →
              T (x : V.toFrechet.Space) = α.transform (χ Ω) • y)
    (δ : ComplexGroup n) (hReg : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (ν : Measure (LeftQuotient (twistedCentralizer σ.inverseUnits δ)))
    (hν : IsFiniteMeasureOnCompacts ν)
    (hRight : ∀ g : ComplexGroup n, MeasurePreserving
      (rightTranslate (twistedCentralizer σ.inverseUnits δ) g) ν ν)
    (α β : CasimirMultiplier) (hαβ : α.transform w₀ = β.transform w₀) :
    twistedOrbitalIntegral σ.inverseUnits δ ν (M α a) =
      twistedOrbitalIntegral σ.inverseUnits δ ν (M β a) := by
  cases τ with
  | mk τ hSmooth hSmoothInv hMap =>
    change τ = σ.inverseUnits at hτ
    subst τ
    let θ : R.SmoothKAutomorphism := ⟨σ.inverseUnits, hSmooth, hSmoothInv, hMap⟩
    have hClosed : IsClosed (twistedClass (⊤ : Subgroup (ComplexGroup n)) σ.inverseUnits δ) := by
      convert isClosed_twistedOrbit_of_isRegular σ δ hReg using 1
      ext g
      simp [complexTwistedOrbit, mem_twistedClass, twistedConj]
    let : IsFiniteMeasureOnCompacts ν := hν
    have hZero : ∀ η, η.transform w₀ = 0 →
        twistedOrbitalIntegral σ.inverseUnits δ ν (M η a) = 0 :=
      twistedOrbitalProfileVanishing R θ hτinv δ hClosed ν hν hRight
        Ω w₀ M hConv hCasimir h hh a b ha hb hComm
    have hSub (η ξ : CasimirMultiplier) : ∃ γ : CasimirMultiplier,
        (∀ z, γ.transform z = η.transform z - ξ.transform z) ∧
          (M γ a : ComplexGroup n → ℂ) = (M η a : ComplexGroup n → ℂ) - (M ξ a : ComplexGroup n → ℂ) := by
      obtain ⟨γ, -, hTransform, hDiff⟩ := casimirMultiplierDensitySubtraction.{0, 0, w}
        R hCenter (compactInvolution n).units (complexMatrixStarWitness.{w} n)
        μ hμ Ω h hh.1 (fun η => M η a)
        (fun V hAdm χ hχ η T hT x y hy => hScalar V hAdm χ hχ η T hT x y (ha ▸ hy)) η ξ
      exact ⟨γ, hTransform, hDiff⟩
    exact twistedOrbitalIntegral_eq_of_profile_transform R θ δ hClosed ν
      (fun η => M η a) hSub w₀ hZero α β hαβ

theorem complexLefschetzOrbitalProfile (n : ℕ)
    [MeasurableSpace (⊤ : Subgroup (ComplexGroup n))]
    [BorelSpace (⊤ : Subgroup (ComplexGroup n))] :
    ComplexLefschetzOrbitalProfileStatement.{w} n := by
  intro σ J hJ hσ R hK hCenter τ hτ hτinv μ hμ Ω w₀ M hConv hCasimir
    h hh a b ha hb hComm hScalar μG δ hReg c O
  let : O.centralizer.IsHaarMeasure := O.haar
  let : O.centralizer.IsMulRightInvariant := O.rightInvariant
  let : O.quotient.Regular := O.compatible.regular
  have hEqual := complexLefschetzOrbitalIntegral_eq_of_profile n σ R hCenter τ hτ hτinv μ hμ
    Ω w₀ M hConv hCasimir h hh a b ha hb hComm hScalar δ hReg O.quotient inferInstance
    O.compatible.right_invariant
  refine ⟨hEqual, ?_⟩
  intro hNonell B hTube hSmall α hα
  obtain ⟨ε, hε, hAvoid⟩ := (complexTwistedOrbitalSupport n σ J hJ hσ δ hReg).2 R hK B hNonell
  obtain ⟨β, hβ, hβ₁⟩ := hSmall ε hε
  have hβZero := hAvoid β.radius (by rwa [abs_of_nonneg β.radius_nonneg]) (M β a)
    (hTube β a) O.quotient
  exact (hEqual α β (hα.trans hβ₁.symm)).trans hβZero

end Langlands.RealReductive
