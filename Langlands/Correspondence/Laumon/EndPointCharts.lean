import Langlands.Correspondence.Laumon.EndProjectiveStalk

/-!
# The punctured ends map to `𝔾_m ⊆ ℙ¹` through the end traits

At the ends `0` and `∞`, the punctured end trait followed by the map of the end trait to `ℙ¹` is
the map of the punctured end to `𝔾_m` followed by the affine chart of `ℙ¹`
(`puncturedEndToTrait_comp_endTraitToProjectiveLine_zero`, `..._infinity`). At `∞` the end trait
maps through the chart at infinity with coordinate `z = t`, and the point `z = t` is the point
`x = t⁻¹` of the affine chart (`ProjectiveLine.homOfVector_comp_affineChart_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

variable (κ : Type u) [Field κ]

/-- A ring map `φ : κ[X] → R` gives the point `X = φ X` of the affine line over
`Spec R → Spec κ`. -/
theorem specMap_comp_isoSpecPolynomial_inv {R : CommRingCat.{u}} (φ : κ[X] →+* R) :
    Spec.map (CommRingCat.ofHom φ) ≫ (affineLine.isoSpecPolynomial κ).inv =
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (φ.comp C)))
        (fun _ ↦ (Scheme.ΓSpecIso R).inv (φ X)) := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, affineLine.isoSpecPolynomial_inv_over, AffineSpace.homOfVector_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have : AffineSpace.coord (Spec (.of κ)) i = lineCoordinate κ := rfl
    rw [this, isoSpecPolynomial_inv_appTop_lineCoordinate, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl

/-- The constants map of the end trait followed by the inclusion into the end field. -/
theorem endChartCoordinate_comp_C (e : FourierEnd) :
    ((endRing κ).subtype.comp (endChartCoordinate κ e)).comp C =
      (endRing κ).subtype.comp (endConstantHom κ) := by
  ext c
  simp [endChartCoordinate]

/-- At the end `0`, the punctured end trait maps to the affine line by `x ↦ t` through the end
trait. -/
theorem puncturedEndToTrait_comp_endTraitToChart_zero :
    puncturedEndToTrait κ .zero ≫ endTraitToChart κ .zero = puncturedEndToLine κ .zero := by
  rw [puncturedEndToTrait, endTraitToChart, puncturedEndToLine, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  apply Polynomial.ringHom_ext
  · intro c
    simp [endChartCoordinate]
  · simp [endChartCoordinate, endLineCoordinate, FourierEnd.coordinateExponent]

/-- **The end `0` through its trait.** The punctured end trait at `0`, followed by the end trait's
map to `ℙ¹`, is the map of the punctured end to `𝔾_m` followed by the affine chart. -/
theorem puncturedEndToTrait_comp_endTraitToProjectiveLine_zero :
    puncturedEndToTrait κ .zero ≫ endTraitToProjectiveLine κ .zero =
      puncturedEndToGm κ .zero ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ)) := by
  rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc,
    ← puncturedEndToTrait_comp_endTraitToChart_zero]
  rfl

/-- **The end `∞` through its trait.** The punctured end trait at `∞`, followed by the end trait's
map to `ℙ¹` (through the chart at infinity, `z ↦ [1 : z]` with `z = t`), is the map of the
punctured end to `𝔾_m` (`x = t⁻¹`) followed by the affine chart: the points `z = t` and
`x = t⁻¹` of the two charts agree (`ProjectiveLine.homOfVector_comp_affineChart_eq`). -/
theorem puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity :
    puncturedEndToTrait κ .infinity ≫ endTraitToProjectiveLine κ .infinity =
      puncturedEndToGm κ .infinity ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ)) := by
  rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc]
  change (puncturedEndToTrait κ .infinity ≫ endTraitToChart κ .infinity) ≫
      ProjectiveLine.infinityChart (Spec (.of κ)) = _
  rw [puncturedEndToTrait, endTraitToChart, puncturedEndToLine, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, specMap_comp_isoSpecPolynomial_inv κ (R := .of (endField κ)),
    specMap_comp_isoSpecPolynomial_inv κ (R := .of (endField κ))]
  set t : endField κ := ((endUniformizer κ .infinity : endRing κ) : endField κ) with ht
  have ht0 : t ≠ 0 := by
    intro h
    apply RatFunc.X_ne_zero (K := κ)
    apply (algebraMap (RatFunc κ) (endField κ)).injective
    rw [map_zero]
    exact h
  let γ := (Scheme.ΓSpecIso (CommRingCat.of (endField κ))).inv.hom
  let u : Γ(Spec (.of (endField κ)), ⊤)ˣ :=
    ⟨γ t⁻¹, γ t, by rw [← map_mul, inv_mul_cancel₀ ht0, map_one],
      by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]⟩
  have hg : (eval₂RingHom ((endRing κ).subtype.comp (endConstantHom κ))
      (endLineCoordinate κ .infinity)).comp C =
      ((endRing κ).subtype.comp (endChartCoordinate κ .infinity)).comp C := by
    rw [endChartCoordinate_comp_C]
    ext c
    simp
  have hv : (eval₂RingHom ((endRing κ).subtype.comp (endConstantHom κ))
      (endLineCoordinate κ .infinity)) X = t⁻¹ := by
    simp [endLineCoordinate, FourierEnd.coordinateExponent, ht]
  have hv' : ((endRing κ).subtype.comp (endChartCoordinate κ .infinity)) X = t := by
    simp [endChartCoordinate, ht]
  rw [hg, hv, hv']
  change _ = AffineSpace.homOfVector _ (fun _ ↦ ((u : Γ(Spec (.of (endField κ)), ⊤)ˣ) :
    Γ(Spec (.of (endField κ)), ⊤))) ≫ _
  rw [ProjectiveLine.homOfVector_comp_affineChart_eq]
  rfl

end Langlands.Henniart.Laumon
