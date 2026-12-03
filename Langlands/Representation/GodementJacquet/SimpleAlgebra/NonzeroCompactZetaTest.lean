import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar
import Langlands.LocalField.SmoothCharacterNormProof
import Mathlib.Topology.LocallyConstant.Algebra

/-! # A compact-open test with a nonzero constant direct zeta value -/

noncomputable section

open MeasureTheory Filter Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GodementJacquet.SimpleAlgebra

/-- A coefficient equal to one near identity admits a direct test supported on a compact open
subset of the units on which the regular determinant has absolute value one. Its shifted zeta
integral is a nonzero constant. -/
def NonzeroCompactZetaTestStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (T : F.TopologicalData)
    (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
    letI : TopologicalSpace F.Carrier := T.topology
    letI : TopologicalSpace B := moduleTopology F.Carrier B
    letI : MeasurableSpace B := borel B
    ∀ (μ : Measure B) [μ.IsAddHaarMeasure] (n : ℕ) (f : B → ℂ),
      (∀ᶠ g : Bˣ in 𝓝 1, f g.val = 1) →
      ∃ (C : Set B) (Φ : SchwartzBruhat B), IsCompact C ∧ IsOpen C ∧ 1 ∈ C ∧
        (∀ x ∈ C, IsUnit x ∧ f x = 1 ∧ T.normalizedAbs (LinearMap.det (LinearMap.mulLeft F.Carrier x)) = 1) ∧
        (Φ : B → ℂ) = C.indicator (fun _ => 1) ∧
        RatFunc.C ((μ.real C : ℝ) : ℂ) ≠ 0 ∧
        HasShiftedSimpleZetaValue T.residueCardinality T.normalizedAbs n μ (Φ : B → ℂ)
          f (RatFunc.C ((μ.real C : ℝ) : ℂ))

set_option maxHeartbeats 1500000 in
/-- Translate a compact open additive subgroup into the common neighborhood of identity
for the coefficient and the determinant, then integrate its characteristic function. -/
theorem nonzeroCompactZetaTest : NonzeroCompactZetaTestStatement := by
  intro p _ F T B _ _ _
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let : IsModuleTopology F.Carrier B := ⟨rfl⟩
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F.Carrier B
  let : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  let : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  intro μ _ n f hf
  have hnorm : IsOpen {z : F.Carrier | T.normalizedAbs z = 1} := by
    have he : {z : F.Carrier | T.normalizedAbs z = 1} =
        {z : F.Carrier | ValuativeRel.valuation F.Carrier z = 1} :=
      Set.ext fun z => T.normalizedAbs_eq_one_iff_valuation_eq_one z
    rw [he]
    simpa only [Valuation.restrict_eq_one_iff] using
      (ValuativeRel.valuation F.Carrier).isOpen_sphere (r := 1) one_ne_zero
  let det (x : B) := LinearMap.det (LinearMap.mulLeft F.Carrier x)
  have hdet : Continuous det := by
    let b := Module.finBasis F.Carrier B
    have hmat : Continuous (Algebra.leftMulMatrix b) :=
      IsModuleTopology.continuous_of_linearMap (Algebra.leftMulMatrix b).toLinearMap
    change Continuous fun x : B => LinearMap.det (Algebra.lmul F.Carrier B x)
    simpa only [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix] using hmat.matrix_det
  have hdet1 : det 1 = 1 := by
    change LinearMap.det (LinearMap.mulLeft F.Carrier (1 : B)) = _
    rw [show LinearMap.mulLeft F.Carrier (1 : B) = LinearMap.id by
      ext x
      simp, LinearMap.det_id]
  have hd : ∀ᶠ g : Bˣ in 𝓝 1, T.normalizedAbs (det g.val) = 1 :=
    (hnorm.preimage (hdet.comp hval.continuous)).mem_nhds (by
      change T.normalizedAbs (det 1) = 1
      rw [hdet1, T.normalizedAbs_one])
  let U : Set Bˣ := {g | f g.val = 1 ∧ T.normalizedAbs (det g.val) = 1}
  have hU : (Units.val : Bˣ → B) '' U ∈ 𝓝 (1 : B) := hval.isOpenMap.image_mem_nhds (hf.and hd)
  let e := Homeomorph.addLeft (1 : B)
  have he : e ⁻¹' ((Units.val : Bˣ → B) '' U) ∈ 𝓝 (0 : B) := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    change (Units.val : Bˣ → B) '' U ∈ 𝓝 ((1 : B) + 0)
    rwa [add_zero]
  obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_subset _ he
  let C := e '' (L : Set B)
  have hCo : IsOpen C := e.isOpenMap _ hLo
  have hCc : IsCompact C := hLc.image e.continuous
  have hC₁ : (1 : B) ∈ C := ⟨0, L.zero_mem, add_zero 1⟩
  have hC (x : B) (hx : x ∈ C) : IsUnit x ∧ f x = 1 ∧ T.normalizedAbs (det x) = 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨g, hg, hgz⟩ := hL hz
    rw [← hgz]
    exact ⟨g.isUnit, hg⟩
  let Φ : SchwartzBruhat B :=
    ⟨C.indicator (fun _ => 1),
      (LocallyConstant.charFn ℂ ⟨hCc.isClosed, hCo⟩).isLocallyConstant,
      HasCompactSupport.intro' hCc hCc.isClosed fun x hx => Set.indicator_of_notMem hx _⟩
  have hvalue (s : ℂ) : simpleZetaIntegrand T.normalizedAbs n (Φ : B → ℂ) f s =
      C.indicator (fun _ => 1) := by
    funext x
    change C.indicator (fun _ => (1 : ℂ)) x * f x * reducedNormPower T.normalizedAbs n x (s - n) = _
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, (hC x hx).2.1, reducedNormPower]
      change 1 * 1 * (T.normalizedAbs (det x) : ℂ) ^ ((s - n) / n) = _
      rw [(hC x hx).2.2, Complex.ofReal_one, Complex.one_cpow, mul_one, mul_one]
    · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul]
  have hc : (μ.real C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (hCo.measure_pos μ ⟨1, hC₁⟩).ne' hCc.measure_lt_top.ne).ne'
  refine ⟨C, Φ, hCc, hCo, hC₁, hC, rfl, (map_ne_zero RatFunc.C).mpr hc, ?_⟩
  refine ⟨⟨0, fun s _ => ?_⟩, ⟨0, fun s _ => ?_⟩⟩
  · rw [hvalue, integrable_indicator_iff hCo.measurableSet]
    exact integrableOn_const hCc.measure_ne_top
  · refine ⟨by simp, ?_⟩
    change (∫ x, simpleZetaIntegrand T.normalizedAbs n (Φ : B → ℂ) f
      (s + simpleZetaShift n) x ∂μ) = _
    rw [hvalue, integral_indicator_const _ hCo.measurableSet, RatFunc.eval_C,
      RingHom.id_apply, Complex.real_smul, mul_one]

end Langlands.GodementJacquet.SimpleAlgebra
