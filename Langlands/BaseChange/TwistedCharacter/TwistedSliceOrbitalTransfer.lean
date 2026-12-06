import Langlands.BaseChange.TwistedCharacter.TwistedSlicePrincipalAveraging
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.HarmonicAnalysis.Distribution.PrincipalOrbitIntegrals
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures

/-! # Orbital integral transfer on a twisted conjugation slice -/

noncomputable section

namespace Langlands.BaseChange

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set
  HarmonicAnalysis UnitConjugation TraceFormula _root_.Topology

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)
  {V : Set (adjointFixedAlgebra α)} (hV : V ⊆ adjointConjugationDomain α)

local notation "S" => adjointFixedAlgebra α
local notation "a" => Units.map α.toMonoidHom
local notation "Ω" => range (twistedSliceConjugation α hV)

/-- The point of the translated twisted component associated with a slice coordinate. -/
def twistedSlicePoint (y : V) : Rˣ := twistedSliceConjugation α hV (1, y)

local notation "K(" y ")" => twistedCentralizer a (twistedSlicePoint α hV y)
local notation "T(" y ")" => conjugationCentralizer (Subtype.val y)

omit [CompleteSpace R] in
theorem twistedSliceConjugation_inv (g : Rˣ) (y : V) :
    twistedSliceConjugation α hV (g⁻¹, y) =
      twistedConj a g (twistedSlicePoint α hV y) := by
  simp [twistedSlicePoint, twistedSliceConjugation, adjointConjugationOnUnits,
    twistedConj, map_inv]

/-- The twisted orbit map of a slice point, with values in the slice saturation. -/
def twistedSliceOrbitMap (y : V) : LeftQuotient K(y) → Ω :=
  descend K(y) (fun g => twistedSliceToSaturation α hV (g⁻¹, y)) (by
    intro c g
    apply Subtype.ext
    simp only [twistedSliceToSaturation_val, twistedSliceConjugation_inv, ← twistedConj_mul]
    rw [show twistedConj a c.val (twistedSlicePoint α hV y) = twistedSlicePoint α hV y
      from c.property])

omit [CompleteSpace R] in
@[simp] theorem twistedSliceOrbitMap_mk (y : V) (g : Rˣ) :
    twistedSliceOrbitMap α hV y (leftQuotientMap K(y) g) =
      twistedSliceToSaturation α hV (g⁻¹, y) := rfl

theorem continuous_twistedSliceOrbitMap (y : V) : Continuous (twistedSliceOrbitMap α hV y) := by
  apply (leftQuotient_isOpenQuotientMap K(y)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun g : Rˣ => twistedSliceToSaturation α hV (g⁻¹, y))
  exact ((continuous_twistedSliceConjugation α hV).comp
    (continuous_inv.prodMk continuous_const)).subtype_mk _

private def fixedSliceOrbitMap
    (hInv : ∀ u : Sˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V)
    (y : V) : LeftQuotient T(y) → V :=
  descend T(y) (fun h => conjugationHomeomorphOn V hInv h⁻¹ y) (by
    intro c h
    apply Subtype.ext
    change conjugationHomeomorph (c.val * h)⁻¹ y.val = conjugationHomeomorph h⁻¹ y.val
    have hc : conjugationHomeomorph c.val⁻¹ y.val = y.val :=
      (mem_conjugationCentralizer_iff_smul y.val c.val⁻¹).mp (T(y).inv_mem c.property)
    rw [mul_inv_rev, conjugationHomeomorph_mul, hc])

variable [LocallyCompactSpace Rˣ] [SecondCountableTopology Rˣ] [TotallyDisconnectedSpace Rˣ]
  [LocallyCompactSpace (adjointFixedAlgebra α)ˣ] [SecondCountableTopology (adjointFixedAlgebra α)ˣ]
  [LocallyCompactSpace V] [TotallyDisconnectedSpace V]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra α)ˣ] [BorelSpace (adjointFixedAlgebra α)ˣ]

/-- One descended test compares the twisted and fixed-algebra orbital integrals
at every point of the slice with compatible quotient and stabilizer measures. -/
theorem exists_twistedSliceOrbitalTransfer (hOpen : IsOpen V)
    (hInv : ∀ u : Sˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V)
    (hTransport : ∀ x ∈ V, ∀ y ∈ V, ∀ r : R,
      r * (1 + x.val) = (1 + y.val) * α r → α r = r)
    (μG : Measure Rˣ) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    (μS : Measure Sˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat Ω) :
    ∃ b : SchwartzBruhat S,
      ∀ (y : V) [MeasurableSpace K(y)] [BorelSpace K(y)] [MeasurableSpace T(y)] [BorelSpace T(y)]
        [MeasurableSpace (LeftQuotient K(y))] [BorelSpace (LeftQuotient K(y))]
        [MeasurableSpace (LeftQuotient T(y))] [BorelSpace (LeftQuotient T(y))]
        (μK : Measure K(y)) [μK.IsHaarMeasure] [μK.IsMulRightInvariant] [μK.Regular]
        (μT : Measure T(y)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (νG : Measure (LeftQuotient K(y))) (νS : Measure (LeftQuotient T(y))),
        IsCompatible K(y) μG μK νG → IsCompatible T(y) μS μT νS →
        μK.map Subtype.val =
          μT.map (fun t : T(y) => Units.map (adjointFixedAlgebra α).val.toMonoidHom t.val) →
        (∀ c : SchwartzBruhat S, Integrable (orbitalIntegrand y.val c) νS) →
        Integrable (f ∘ twistedSliceOrbitMap α hV y) νG ∧
          (∫ z, f (twistedSliceOrbitMap α hV y z) ∂νG) =
            ∫ z, orbitalIntegrand y.val b z ∂νS := by
  obtain ⟨P, hSurj, hP⟩ := exists_twistedSlicePrincipalAveraging α hV hOpen hInv hTransport μS
  obtain ⟨c, hc⟩ := hSurj f
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μG) c
  refine ⟨SchwartzBruhat.extendZero hOpen b, ?_⟩
  intro y _ _ _ _ _ _ _ _ μK _ _ _ μT _ _ νG νS hνG hνS hMeasure hconv
  have hα : Continuous (α : R → R) := α.toLinearMap.toContinuousLinearMap.continuous
  have hK : IsClosed (K(y) : Set Rˣ) :=
    isClosed_twistedCentralizer a (hα.units_map α.toMonoidHom) (twistedSlicePoint α hV y)
  have hT := isClosed_conjugationCentralizer y.val
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction K(y) hK μK
  let ξ := fixedSliceOrbitMap α hInv y
  have hξ (d : SchwartzBruhat V) :
      orbitalIntegrand y.val (SchwartzBruhat.extendZero hOpen d) = fun z => d (ξ z) := by
    funext z
    obtain ⟨h, rfl⟩ := (leftQuotient_isOpenQuotientMap T(y)).surjective z
    exact SchwartzBruhat.extendZero_apply_subtype hOpen d (ξ (leftQuotientMap T(y) h))
  have hξconv (d : SchwartzBruhat V) : Integrable (fun z => d (ξ z)) νS := by
    rw [← hξ d]
    exact hconv (SchwartzBruhat.extendZero hOpen d)
  let j := Units.map (adjointFixedAlgebra α).val.toMonoidHom
  have hFiber (g : Rˣ) : (f ∘ twistedSliceOrbitMap α hV y) (leftQuotientMap K(y) g) =
      ∫ h, c (g⁻¹ * j h, ξ (leftQuotientMap T(y) h)) ∂μS := by
    change f (twistedSliceToSaturation α hV (g⁻¹, y)) = _
    rw [← hc, hP]
    rfl
  obtain ⟨hi, he⟩ := SchwartzBruhat.principalOrbitIntegral_eq j
    (continuous_subtype_val.units_map (adjointFixedAlgebra α).val.toMonoidHom)
    hK hT hνG hνS hMeasure hρ ξ hξconv c (f ∘ twistedSliceOrbitMap α hV y)
    (f.continuous.comp (continuous_twistedSliceOrbitMap α hV y)).measurable hFiber
  refine ⟨hi, he.trans ?_⟩
  rw [hξ b]

end Langlands.BaseChange
