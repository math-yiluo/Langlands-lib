import Langlands.Endoscopy.Cover.QuadraticAuxiliaryTransfer
import Langlands.Endoscopy.EllipticSL2.RealComparison
import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Endoscopy.EllipticSL2.PadicComparison

/-! # Local auxiliary transfer for every continuous quadratic Weil cocycle -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 RealSheets MeasureTheory
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup
attribute [local instance high] torusTopology

section Real

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : ℝˣ) {u : ℝˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- Real auxiliary transfer with twist read from the embedding. -/
def realWeilAuxiliaryTransfer : groupTests →ₗ[ℂ] realAuxiliaryTests (auxiliaryTwist hr).toMonoidHom :=
  realAuxiliaryTransfer a μ dt t (ρ := (auxiliaryTwist hr).toMonoidHom)
    (auxiliaryCharacter_smooth (auxiliaryTwist hr))

variable (hu : u ∉ normSubgroup d) {χ : (Extension d)ˣ →ₜ* ℂˣ} (hχ : IsChi d χ.toMonoidHom)
  (s : ℝˣ) {b : ℝˣ} (hb : b ∉ normSubgroup d) {m : RegularMeasures d b}
  (hm : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include hu hb hm in
theorem transfersWeilAuxiliary_iff_real (f : groupTests)
    (A : realAuxiliaryTests (auxiliaryTwist hr).toMonoidHom) :
    TransfersWeilAuxiliary hχ hr s AbsoluteValue.abs t f.val (realLambda a) m A.val ↔
      A = realWeilAuxiliaryTransfer a μ dt t hr f :=
  (transfersWeilAuxiliary_iff hχ hr s (localStatement.2.1 d).1 hu _ t f.val _ m A.val).trans
    (transfersAuxiliary_iff_eq_realAuxiliaryTransfer a μ dt t (ρ := (auxiliaryTwist hr).toMonoidHom)
      (auxiliaryCharacter_smooth (auxiliaryTwist hr)) f hb hm A χ.toMonoidHom _ s hχ
      ((hχ.comparison_iff _).mpr rfl))

include hu hb hm in
theorem exists_realWeilAuxiliary_iff [dt.IsHaarMeasure]
    (A : realAuxiliaryTests (auxiliaryTwist hr).toMonoidHom) :
    (∃ f : groupTests,
      TransfersWeilAuxiliary hχ hr s AbsoluteValue.abs t f.val (realLambda a) m A.val) ↔
    ∀ y, A.val.val y⁻¹ * (auxiliaryTwist hr y : ℂ) ^ 2 = A.val.val y := by
  refine Iff.trans ?_ (mem_range_realAuxiliaryTransfer a μ dt t (ρ := (auxiliaryTwist hr).toMonoidHom)
    (auxiliaryCharacter_smooth (auxiliaryTwist hr)) A)
  rw [LinearMap.mem_range]
  exact exists_congr fun f => (transfersWeilAuxiliary_iff_real a μ dt t hr hu hχ s hb hm f A).trans
    eq_comm

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable {d : F.Carrier} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, F.Carrier))]
  [BorelSpace (SL(2, F.Carrier))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure] (dt : Measure (Torus d))
  (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ) {u : F.Carrierˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- Nonarchimedean auxiliary transfer with twist read from the embedding. -/
def padicWeilAuxiliaryTransfer :
    SchwartzBruhat (SL(2, F.Carrier)) →ₗ[ℂ] auxiliaryTests (auxiliaryTwist hr).toMonoidHom :=
  padicAuxiliaryTransfer μ dt ψ t (ρ := (auxiliaryTwist hr).toMonoidHom) (auxiliaryTwist hr).continuous

variable (hu : u ∉ normSubgroup d) {χ : (Extension d)ˣ →ₜ* ℂˣ} (hχ : IsChi d χ.toMonoidHom)
  (s : F.Carrierˣ) {b : F.Carrierˣ} (hb : b ∉ normSubgroup d) {m : RegularMeasures d b}
  (hm : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include hu hb hm in
theorem transfersWeilAuxiliary_iff_padic (f : SchwartzBruhat (SL(2, F.Carrier)))
    (A : auxiliaryTests (auxiliaryTwist hr).toMonoidHom) :
    TransfersWeilAuxiliary hχ hr s (residueNormalizedAbsoluteValue F.Carrier) t f (padicLambda d ψ)
      m A.val ↔ A = padicWeilAuxiliaryTransfer μ dt ψ t hr f :=
  (transfersWeilAuxiliary_iff hχ hr s (localStatement.1 F.Carrier d).1 hu _ t f _ m A.val).trans
    (transfersAuxiliary_iff_eq_padicAuxiliaryTransfer μ dt ψ t (ρ := (auxiliaryTwist hr).toMonoidHom)
      (auxiliaryTwist hr).continuous f hb hm A χ.toMonoidHom _ s hχ ((hχ.comparison_iff _).mpr rfl))

include hu hb hm in
theorem exists_padicWeilAuxiliary_iff [dt.IsHaarMeasure]
    (A : auxiliaryTests (auxiliaryTwist hr).toMonoidHom) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), TransfersWeilAuxiliary hχ hr s
      (residueNormalizedAbsoluteValue F.Carrier) t f (padicLambda d ψ) m A.val) ↔
    ∀ y, A.val.val y⁻¹ * (auxiliaryTwist hr y : ℂ) ^ 2 = A.val.val y := by
  refine Iff.trans ?_ (mem_range_padicAuxiliaryTransfer μ dt ψ t (ρ := (auxiliaryTwist hr).toMonoidHom)
    (auxiliaryTwist hr).continuous A)
  rw [LinearMap.mem_range]
  exact exists_congr fun f => (transfersWeilAuxiliary_iff_padic μ dt ψ t hr hu hχ s hb hm f A).trans
    eq_comm

end Padic

end Langlands.Endoscopy.Cover.EndoscopicSL2
