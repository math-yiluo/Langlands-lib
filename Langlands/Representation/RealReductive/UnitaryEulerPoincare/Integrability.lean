import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Shimura.Unitary.ClosedUnitaryOrbit
import Langlands.TraceFormula.TwistedOrbitHomeomorph

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open _root_.Polynomial MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace
  Langlands.TraceFormula

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

variable {n : ℕ}

local instance : LocallyCompactSpace (MatrixAlgebra n) :=
  inferInstanceAs (LocallyCompactSpace (Unit → Fin n → Fin n → ℂ))

local instance : SecondCountableTopology (MatrixAlgebra n) :=
  inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))

local instance : SecondCountableTopology (MatrixAlgebra n)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

local instance : SecondCountableTopology (ComplexGroup n) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

local instance : SigmaCompactSpace (ComplexGroup n) :=
  sigmaCompactSpace_of_locallyCompact_secondCountable

/-- The automorphism `θ(g) = σ(g)⁻¹` of `GL_n(ℂ)`, as a topological group automorphism. -/
def inverseUnitsContinuous (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) :
    ComplexGroup n ≃ₜ* ComplexGroup n :=
  { σ.inverseUnits with
    continuous_toFun := continuous_inverseUnits σ
    continuous_invFun := continuous_inverseUnits σ }

/-- **Integrability of twisted orbital integrals with regular norm.** If the twisted norm of
`δ` is regular, the twisted orbit function of a continuous compactly supported function is
integrable for every quotient measure finite on compact sets. -/
theorem integrable_twistedOrbitFunction (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (h : ComplexGroup n → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) (δ : ComplexGroup n)
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (ν : Measure (Langlands.Induction.LeftQuotient (twistedCentralizer σ.inverseUnits δ)))
    [hν : IsFiniteMeasureOnCompacts ν] :
    Integrable (twistedOrbitFunction σ.inverseUnits δ h) ν :=
  @twistedOrbitFunction_integrable_of_isClosed _ _ _ (inverseUnitsContinuous σ) δ _ _ _ _
    (isClosed_twistedOrbit_of_isRegular σ δ hr) (ClozelRealPlace.quotientMeasurableSpace _)
    (ClozelRealPlace.quotient_borelSpace _) ν hν h hc hs

/-- The unitary group of `σ` is closed in `GL_n(ℂ)`. -/
theorem isClosed_unitary (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) :
    IsClosed (σ.unitary : Set (ComplexGroup n)) := by
  change IsClosed {a : ComplexGroup n | MonoidHom.id _ a = σ.inverseUnits.toMonoidHom a}
  exact isClosed_eq continuous_id (continuous_inverseUnits σ)

local instance (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) : LocallyCompactSpace σ.unitary :=
  (isClosed_unitary σ).locallyCompactSpace

local instance (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) :
    SecondCountableTopology σ.unitary :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) : SigmaCompactSpace σ.unitary :=
  sigmaCompactSpace_of_locallyCompact_secondCountable

open scoped Matrix.Norms.Operator in
/-- **Closed orbits in the unitary group.** The conjugacy class in `U` of a point regular in
`GL_n(ℂ)` is closed. -/
theorem isClosed_unitaryOrbit (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (γ : σ.unitary)
    (hr : ClozelRealPlace.IsRegular (γ : ComplexGroup n)) :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl σ.unitary) γ) := by
  let intoLevel (g : σ.unitary) : σ.SimilitudeLevel 1 := ⟨g.val, by
    apply Units.ext
    exact (σ.mem_unitary_iff g.val).mp g.property⟩
  have hInto : Continuous intoLevel := continuous_subtype_val.subtype_mk _
  have hz : aeval (intoLevel γ).val.val (matrixOf (γ : ComplexGroup n)).charpoly = 0 := by
    change aeval ((γ : ComplexGroup n) : MatrixAlgebra n) (matrixOf (γ : ComplexGroup n)).charpoly = 0
    rw [Polynomial.aeval_pi]
    funext u
    exact Matrix.aeval_self_charpoly _
  have hClosed := (σ.isClosed_unitaryOrbit_of_separable_complex 1 (intoLevel γ) hr hz).preimage
    hInto
  convert hClosed using 1
  ext y
  change (∃ g : σ.unitary, g⁻¹ * γ * g = y) ↔ ∃ k : σ.unitary, k.val * γ.val = y.val * k.val
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change g.val⁻¹ * γ.val = (g.val⁻¹ * γ.val * g.val) * g.val⁻¹
    group
  · rintro ⟨k, hk⟩
    refine ⟨k⁻¹, Subtype.ext ?_⟩
    change (k.val⁻¹)⁻¹ * γ.val * k.val⁻¹ = y.val
    rw [inv_inv]
    exact mul_inv_eq_iff_eq_mul.mpr hk

/-- **Integrability of orbital integrals on the unitary group.** At a point regular in
`GL_n(ℂ)`, the orbit function of a continuous compactly supported function on `U` is
integrable for every quotient measure finite on compact sets. -/
theorem integrable_unitaryOrbitFunction (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (h : σ.unitary → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) (γ : σ.unitary)
    (hr : ClozelRealPlace.IsRegular (γ : ComplexGroup n))
    (ν : Measure (Langlands.Induction.LeftQuotient (twistedCentralizer (MonoidHom.id σ.unitary) γ)))
    [hν : IsFiniteMeasureOnCompacts ν] :
    Integrable (twistedOrbitFunction (MonoidHom.id σ.unitary) γ h) ν :=
  @twistedOrbitFunction_integrable_of_isClosed _ _ _ (ContinuousMulEquiv.refl σ.unitary) γ _ _ _ _
    (isClosed_unitaryOrbit σ γ hr) (ClozelRealPlace.quotientMeasurableSpace _)
    (ClozelRealPlace.quotient_borelSpace _) ν hν h hc hs

end Langlands.RealReductive.UnitaryEulerPoincare
