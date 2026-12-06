import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Product orbital measures for the Harris geometric side -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open MeasureTheory Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => (normOne σ)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-- The product coordinates of the quotient by the positive real scalars. -/
abbrev orbitProductCoordinates : G₁ × Gf ≃ₜ* H :=
  ⟨MulEquiv.refl _, continuous_id, continuous_id⟩

variable (r : σ.similitudes)

local notation "C₁" =>
  twistedCentralizer (MonoidHom.id G₁) ((orbitProductCoordinates σ).symm (rationalPoint σ r)).1
local notation "Cf" =>
  twistedCentralizer (MonoidHom.id Gf) ((orbitProductCoordinates σ).symm (rationalPoint σ r)).2
local notation "C" => centralizer σ r

/-- The quotient measure from compatible real and finite orbital measures in product
coordinates. -/
def kottwitzOrbitProductMeasure (ν₁ : Measure (LeftQuotient C₁)) (νf : Measure (LeftQuotient Cf)) :
    Measure (LeftQuotient C) :=
  twistedOrbitProductMeasure (orbitProductCoordinates σ) (MonoidHom.id G₁) (MonoidHom.id Gf)
    (MonoidHom.id H) (fun _ => rfl) (rationalPoint σ r) ν₁ νf

/-- The centralizer measure transported from the real and finite centralizers. -/
def kottwitzCentralizerProductMeasure (m₁ : Measure C₁) (mf : Measure Cf) : Measure C :=
  twistedCentralizerProductMeasure (orbitProductCoordinates σ) (MonoidHom.id G₁) (MonoidHom.id Gf)
    (MonoidHom.id H) (fun _ => rfl) (rationalPoint σ r) m₁ mf

theorem orbitalIntegral_kottwitzOrbitProductMeasure
    (ν₁ : Measure (LeftQuotient C₁)) (νf : Measure (LeftQuotient Cf))
    [SFinite ν₁] [SFinite νf] (fInf : σ.Points ℝ → ℂ) (φ : Gf → ℂ) :
    orbitalIntegral (rationalPoint σ r) (kottwitzOrbitProductMeasure σ r ν₁ νf)
      (orbitTest σ fInf φ r) =
    orbitalIntegral (normalized σ (σ.diagonalPoints ℝ r)) ν₁
      (fun a => fInf (scalarPoint σ (scale σ (σ.diagonalPoints ℝ r)) * a.val)) *
    orbitalIntegral (σ.finiteAdelicDiagonal r) νf φ := by
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : SecondCountableTopology (LeftQuotient C₁) :=
    (leftQuotient_isOpenQuotientMap C₁).secondCountableTopology
  exact twistedOrbitalIntegral_product (orbitProductCoordinates σ)
    (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) (fun _ => rfl) (rationalPoint σ r) ν₁ νf
      (fun a => fInf (scalarPoint σ (scale σ (σ.diagonalPoints ℝ r)) * a.val)) φ

theorem kottwitzOrbitProductMeasure_isCompatible [T2Space Gf]
    [LocallyCompactSpace Gf] [SecondCountableTopology Gf]
    (μ₁ : Measure G₁) [IsFiniteMeasureOnCompacts μ₁]
    (μf : Measure Gf) [IsFiniteMeasureOnCompacts μf] {μH : Measure H}
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (m₁ : Measure C₁) [IsFiniteMeasureOnCompacts m₁] [SigmaFinite m₁] [m₁.IsMulRightInvariant]
    (mf : Measure Cf) [IsFiniteMeasureOnCompacts mf] [SigmaFinite mf] [mf.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient C₁)) (νf : Measure (LeftQuotient Cf))
    (h₁ : IsCompatible C₁ μ₁ m₁ ν₁) (hf : IsCompatible Cf μf mf νf) :
    letI : (kottwitzCentralizerProductMeasure σ r m₁ mf).IsMulRightInvariant :=
      twistedCentralizerProductMeasure_rightInvariant (orbitProductCoordinates σ)
        (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) (fun _ => rfl) (rationalPoint σ r) m₁ mf
    IsCompatible C μH (kottwitzCentralizerProductMeasure σ r m₁ mf)
      (kottwitzOrbitProductMeasure σ r ν₁ νf) := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hC₁ : IsClosed (C₁ : Set G₁) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hCf : IsClosed (Cf : Set Gf) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have h := twistedOrbitProductMeasure_isCompatible (orbitProductCoordinates σ)
    (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) (fun _ => rfl) (rationalPoint σ r)
      μ₁ μf m₁ mf ν₁ νf hC₁ hCf h₁ hf
  rw [hμ] at h
  exact h

end Langlands.Shimura.KottwitzGlobal
