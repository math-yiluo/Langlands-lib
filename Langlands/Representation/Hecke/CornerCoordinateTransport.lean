import Langlands.Representation.Hecke.UnimodularStar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transport of compact-open Hecke corners by exact Haar coordinates -/

noncomputable section

open MeasureTheory
open MeasureTheory.Measure
open Langlands.HarmonicAnalysis

namespace Langlands.Hecke

universe u v

variable {G : Type u} {M : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  (d : G ≃ₜ* M) (μ : Measure G) (ν : Measure M) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (U : OpenSubgroup G) (V : OpenSubgroup M) (hU : IsCompact (U : Set G)) (hV : IsCompact (V : Set M))
  (hUV : ∀ g, d g ∈ V ↔ g ∈ U)

local notation "CG" => HeckeAlgebra.Corner μ U hU
local notation "CM" => HeckeAlgebra.Corner ν V hV

section Haar

variable [LocallyCompactSpace M] [SecondCountableTopology M]

include hUV in
/-- Compatible compact open subgroups of volume one identify the exact Haar measures. -/
theorem measurePreserving_of_volume_one
    (hμ : μ (U : Set G) = 1) (hν : ν (V : Set M) = 1) : MeasurePreserving d μ ν := by
  let : (μ.map d).IsHaarMeasure := d.isHaarMeasure_map μ
  have hd : Measurable (d : G → M) := d.continuous.measurable
  have hm : μ.map d (V : Set M) = 1 := by
    rw [Measure.map_apply hd V.isOpen.measurableSet,
      show d ⁻¹' (V : Set M) = (U : Set G) from Set.ext hUV, hμ]
  refine ⟨d.continuous.measurable, ?_⟩
  have heq := isMulLeftInvariant_eq_smul (μ.map d) ν
  have hs : haarScalarFactor (μ.map d) ν = 1 := by
    have h := congrArg (fun m : Measure M => m (V : Set M)) heq
    rw [hm, Measure.smul_apply, hν, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  rw [heq, hs, one_smul]

end Haar

private def cornerCoordinateLinear : CM →ₗ[ℂ] CG where
  toFun f :=
    ⟨TestFunction.pullback d.toHomeomorph f.val, by
      constructor
      · intro k x
        change f (d (k.val * x)) = f (d x)
        rw [map_mul]
        exact HeckeAlgebra.Corner.leftInvariant ν V hV f ⟨d k.val, (hUV k.val).mpr k.2⟩ (d x)
      · intro k x
        change f (d (x * k.val)) = f (d x)
        rw [map_mul]
        exact HeckeAlgebra.Corner.rightInvariant ν V hV f ⟨d k.val, (hUV k.val).mpr k.2⟩ (d x)⟩
  map_add' f g := Subtype.ext ((TestFunction.pullback d.toHomeomorph).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((TestFunction.pullback d.toHomeomorph).map_smul c f.val)

private theorem cornerCoordinateLinear_apply (f : CM) (g : G) :
    cornerCoordinateLinear d μ ν U V hU hV hUV f g = f (d g) := rfl

variable (hμν : MeasurePreserving d μ ν)

/-- Pullback by a measure-preserving topological group equivalence identifies
the two compact-open Hecke algebras. -/
def cornerCoordinateEquiv : CM ≃ₐ[ℂ] CG := by
  let L := cornerCoordinateLinear d μ ν U V hU hV hUV
  let em := d.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em μ ν := hμν
  have hu : μ (U : Set G) = ν (V : Set M) := by
    rw [← hμν.measure_preimage V.isOpen.measurableSet.nullMeasurableSet]
    exact congrArg μ (Set.ext hUV).symm
  have hOne : L 1 = 1 := by
    apply HeckeAlgebra.Corner.toHeckeAlgebra_injective μ U hU
    apply HeckeAlgebra.ext
    intro x
    change HeckeAlgebra.normalizedIndicator ν V hV (d x) = HeckeAlgebra.normalizedIndicator μ U hU x
    simp only [HeckeAlgebra.normalizedIndicator_apply, measureReal_def, hu]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hUV x).mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hg => hx ((hUV x).mp hg))]
  have hMul (f g : CM) : L (f * g) = L f * L g := by
    apply HeckeAlgebra.Corner.toHeckeAlgebra_injective μ U hU
    apply HeckeAlgebra.ext
    intro x
    change (f * g) (d x) = (L f * L g) x
    rw [HeckeAlgebra.Corner.mul_apply, HeckeAlgebra.Corner.mul_apply]
    simp only [L, cornerCoordinateLinear_apply, map_mul, map_inv]
    exact (hem.integral_comp' (fun y => f y * g (y⁻¹ * d x))).symm
  let E := AlgHom.ofLinearMap L hOne hMul
  refine AlgEquiv.ofBijective E ⟨?_, ?_⟩
  · intro f g hfg
    apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν V hV
    apply HeckeAlgebra.ext
    intro y
    obtain ⟨x, rfl⟩ := d.surjective y
    exact congrArg (fun a : CG => a x) hfg
  · intro f
    have hv (y : M) : d.symm y ∈ U ↔ y ∈ V := by
      simpa only [d.apply_symm_apply] using (hUV (d.symm y)).symm
    let k := cornerCoordinateLinear d.symm ν μ V U hV hU hv f
    refine ⟨k, ?_⟩
    apply HeckeAlgebra.Corner.toHeckeAlgebra_injective μ U hU
    apply HeckeAlgebra.ext
    intro x
    change f (d.symm (d x)) = f x
    rw [d.symm_apply_apply]

@[simp]
theorem cornerCoordinateEquiv_apply (f : CM) (x : G) :
    cornerCoordinateEquiv d μ ν U V hU hV hUV hμν f x = f (d x) := rfl

theorem cornerCoordinateEquiv_star (f : CM) :
    cornerCoordinateEquiv d μ ν U V hU hV hUV hμν (star f) =
      star (cornerCoordinateEquiv d μ ν U V hU hV hUV hμν f) := by
  apply HeckeAlgebra.Corner.toHeckeAlgebra_injective μ U hU
  apply HeckeAlgebra.ext
  intro x
  change star (f (d x)⁻¹) = star (f (d x⁻¹))
  rw [map_inv]

theorem integral_norm_cornerCoordinateEquiv (f : CM) :
    (∫ x, ‖cornerCoordinateEquiv d μ ν U V hU hV hUV hμν f x‖ ∂μ) = ∫ y, ‖f y‖ ∂ν := by
  let em := d.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em μ ν := hμν
  exact hem.integral_comp' (fun y => ‖f y‖)

/-- The corner equivalence retains pointwise values, the star operation of the
corner, which is pointwise complex conjugation composed with inversion
(`(star f) x = conj (f x⁻¹)`), and the exact integral of the pointwise norm in the
corresponding coordinates. -/
def CornerCoordinateTransportStatement : Prop :=
  MeasurePreserving d μ ν → (∀ g, d g ∈ V ↔ g ∈ U) →
  ∃ e : CM ≃ₐ[ℂ] CG, (∀ f x, e f x = f (d x)) ∧
    (∀ f, e (star f) = star (e f)) ∧
    ∀ f, (∫ x, ‖e f x‖ ∂μ) = ∫ y, ‖f y‖ ∂ν

theorem cornerCoordinateTransport : CornerCoordinateTransportStatement d μ ν U V hU hV := by
  intro hμν hUV
  exact ⟨cornerCoordinateEquiv d μ ν U V hU hV hUV hμν,
    cornerCoordinateEquiv_apply d μ ν U V hU hV hUV hμν,
    cornerCoordinateEquiv_star d μ ν U V hU hV hUV hμν,
    integral_norm_cornerCoordinateEquiv d μ ν U V hU hV hUV hμν⟩

end Langlands.Hecke
