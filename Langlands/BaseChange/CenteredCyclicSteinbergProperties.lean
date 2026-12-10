import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.JacquetLanglands.TransferInputs.MatchingTwists
import Langlands.Representation.Classification.SquareIntegrableInductionIrreducibilityProof
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof
import Langlands.Representation.Classification.SupercuspidalSupportCharacterTwist

/-! # Irreducibility and determinant intertwiners of centered cyclic Steinberg products -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open BushnellKutzko BushnellKutzko.SplitTypeJacquet Classification
open CyclicCenteredSteinberg CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
open CyclicPrincipalSeriesRowFactorization (rowShape)
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n

private local instance (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier n

/-- The centered product of the successive Steinberg twists is irreducible
and admissible and has a nonzero intertwiner for the determinant weight. -/
def CenteredCyclicSteinbergPropertiesStatement [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] :
    Prop :=
  ∀ {N n r : ℕ} (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
      (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (κ : F.Carrierˣ →* Circle)
    (_hκ₀ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → κ a = 1)
    (_hζ : IsPrimitiveRoot ((κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ))) : ℂ) r)
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure],
    μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1 →
    let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
    let P := centeredSteinbergProduct.{u,v} F h hn hr ζ
    P.IsIrreducible ∧ IsAdmissible P ∧ ∃ A : Module.End ℂ _, IsKappaIntertwiner κ P A

private abbrev twistedSteinberg (d : ℕ) (z : ℂˣ) :=
  (steinberg.{u,v} F d).twist ((T).determinantUnramifiedCharacter (d + 1) z)
    ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) z)

private theorem twistedSteinberg_properties (d : ℕ) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    let S := twistedSteinberg.{u,v} F d z
    S.representation.IsIrreducible ∧ (T).IsSquareIntegrable S.representation ∧
      IsUnitarizable S.representation := by
  let S := steinberg.{u,v} F d
  let χ := (T).determinantUnramifiedCharacter (d + 1) z
  obtain ⟨hSi, hSq⟩ := steinberg_properties F d
  have hi : (twist χ S.representation).IsIrreducible :=
    (isIrreducible_twist_iff χ S.representation).2 hSi
  have hsq : (T).IsSquareIntegrable (twist χ S.representation) :=
    hSq.unitaryTwist χ ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) z)
      ((T).norm_determinantUnramifiedCharacter (d + 1) z hz)
  exact ⟨hi, hsq, glSquareIntegrableUnitarity p F T _ (Nat.succ_pos d) _ _ hi hsq⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
private theorem inducedSteinberg_isIrreducible {m d r : ℕ}
    (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (hζ : ‖(ζ : ℂ)‖ = 1) :
    (inducedSteinberg.{u,v} F h ζ).IsIrreducible := by
  let B := rowShape h
  let factors (j : Fin B.length) := twistedSteinberg.{u,v} F d (ζ ^ j.val)
  have hz (j : Fin B.length) : ‖((ζ ^ j.val : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
  have hi := squareIntegrableBlockInductionIrreducibility.{u,v} F T (m + 1) (Nat.succ_pos m)
    B factors (fun j => twistedSteinberg_properties F d _ (hz j))
  have e : (((T).normalizedProductInductionFunctor B).obj factors).representation.Equiv
      (inducedSteinberg.{u,v} F h ζ) := by
    refine ((T).normalizedProductInductionObjEquiv B factors).trans ?_
    refine (T).normalizedProductInducedEquiv B (fun j => ?_)
    exact Representation.Equiv.refl _
  exact (isIrreducible_iff_of_equiv e).mp hi

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 700000 in
/-- Apply square-integrable block induction and the single-block twisted
rotation formula to the same normalized product. -/
theorem centeredCyclicSteinbergProperties [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] :
    CenteredCyclicSteinbergPropertiesStatement.{u,v} F := by
  intro N n r h hn hr π hπ hϖ hord q hq κ hκ₀ hζ μF _ hμF ζ P
  have hN : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hcenter : P = inducedSteinberg.{u,v} F h ζ := rfl
  rw [hcenter]
  obtain ⟨hP, A, hA, _⟩ := centered_twisted_rotation_trace_all.{u,v} F
    h hr hπ hϖ hord hq κ hκ₀ hζ μF hμF (glHaar F.Carrier (m + 1))
    (glHaar_integralGL F.Carrier (m + 1))
  exact ⟨inducedSteinberg_isIrreducible F h ζ (Circle.norm_coe _), hP, A, hA⟩

end Langlands.BaseChange
