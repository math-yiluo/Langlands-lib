import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.EndBaseChange

/-!
# The coordinate reflection of a punctured end and of the line

The coordinate reflection `a'` of a punctured end trait (`puncturedEndReflection`) and the
reflection `a : x ↦ -x` of the affine line (`fourierNegation`) are compatible with the map
`ε` of the punctured end to the line (`puncturedEndToLine`): `a' ≫ ε = ε ≫ a`, because both send
the coordinate `x = t ^ (±1)` of the line to `-x`. The reflection `a'` is an involution.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open LocalNumerical

section PolynomialPoints

variable {k : Type u} [Field k] {R : Type u} [CommRing R] (φ : k →+* R) (r : R)

/-- The point `x = r` of the affine line with values in a `k`-algebra `R` lies over the
structure map `Spec R → Spec k`. -/
theorem specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_over :
    Spec.map (CommRingCat.ofHom (eval₂RingHom φ r)) ≫ (affineLine.isoSpecPolynomial k).inv ≫
      (affineLine k ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom φ) := by
  rw [affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp

/-- The coordinate of the line pulls back to `r` along the point `x = r`. -/
theorem specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_appTop_coord :
    (Spec.map (CommRingCat.ofHom (eval₂RingHom φ r)) ≫
        (affineLine.isoSpecPolynomial k).inv).appTop
        (AffineSpace.coord (Spec (.of k)) PUnit.unit) =
      (Scheme.ΓSpecIso (.of R)).inv r := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLine.isoSpecPolynomial_inv,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
    specMap_appTop_ΓSpecIso_inv, specMap_appTop_ΓSpecIso_inv]
  have h : (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1}) (MvPolynomial.X PUnit.unit) =
      Polynomial.X :=
    MvPolynomial.eval₂_X _ _ _
  simp [h]

end PolynomialPoints

section Reflection

variable (k : Type u) [Field k]

/-- The coordinate reflection of the end field extends that of the end ring. -/
theorem endFieldReflection_coe (r : endRing k) :
    endFieldReflection k (r : endField k) = (endRingReflection k r : endField k) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

/-- The coordinate reflection of the end field fixes the constants. -/
theorem endFieldReflection_comp_constants :
    (endFieldReflection k).toRingHom.comp ((endRing k).subtype.comp (endConstantHom k)) =
      (endRing k).subtype.comp (endConstantHom k) := by
  refine RingHom.ext fun c => ?_
  change endFieldReflection k ((endConstantHom k c : endRing k) : endField k) =
    ((endConstantHom k c : endRing k) : endField k)
  rw [endFieldReflection_coe, endRingReflection_endConstantHom]

/-- The coordinate reflection of the end field sends the uniformizer `t` to `-t`. -/
theorem endFieldReflection_endUniformizer (e : FourierEnd) :
    endFieldReflection k ((endUniformizer k e : endRing k) : endField k) =
      -((endUniformizer k e : endRing k) : endField k) := by
  change endFieldReflection k ((endUniformizer k .zero : endRing k) : endField k) =
    -((endUniformizer k .zero : endRing k) : endField k)
  rw [endFieldReflection_coe, endRingReflection_endUniformizer, Subring.coe_neg]

/-- The coordinate reflection of the end field sends the coordinate `x = t ^ (±1)` of the line
to `-x`. -/
theorem endFieldReflection_endLineCoordinate (e : FourierEnd) :
    endFieldReflection k (endLineCoordinate k e) = -endLineCoordinate k e := by
  rw [endLineCoordinate, map_zpow₀, endFieldReflection_endUniformizer]
  cases e <;> simp [FourierEnd.coordinateExponent, inv_neg]

/-- The coordinate reflection of the end field is an involution. -/
theorem endFieldReflection_apply_apply (x : endField k) :
    endFieldReflection k (endFieldReflection k x) = x := by
  have h : (endFieldReflection k).symm = endFieldReflection k := by
    rw [endFieldReflection, IsFractionRing.ringEquivOfRingEquiv_symm]
    congr 1
  conv_lhs => rw [← h]
  exact (endFieldReflection k).symm_apply_apply x

/-- **The coordinate reflection of a punctured end is an involution.** -/
@[reassoc]
theorem puncturedEndReflection_comp_self (e : FourierEnd) :
    puncturedEndReflection k e ≫ puncturedEndReflection k e = 𝟙 _ := by
  rw [puncturedEndReflection, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => endFieldReflection_apply_apply k x)

/-- **The reflection square.** The map of the punctured end trait at `e` to the line intertwines
the coordinate reflection of the end with the reflection `x ↦ -x` of the line. -/
@[reassoc]
theorem puncturedEndReflection_comp_puncturedEndToLine (e : FourierEnd) :
    puncturedEndReflection k e ≫ puncturedEndToLine k e =
      puncturedEndToLine k e ≫ (fourierNegation k).left := by
  change _ = puncturedEndToLine k e ≫ AffineSpace.neg PUnit.{u + 1} (Spec (.of k))
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, AffineSpace.neg_over, puncturedEndToLine,
      Category.assoc, specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_over,
      puncturedEndReflection, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      endFieldReflection_comp_constants]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.neg_appTop_coord, map_neg, puncturedEndToLine,
      specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_appTop_coord, puncturedEndReflection,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
      ← map_neg]
    congr 1
    exact endFieldReflection_endLineCoordinate k e

/-- Reflecting the punctured end, mapping it to the line and reflecting the line is the map of
the punctured end to the line: `a' ≫ ε ≫ a = ε`. -/
theorem puncturedEndReflection_comp_puncturedEndToLine_comp_fourierNegation (e : FourierEnd) :
    puncturedEndReflection k e ≫ puncturedEndToLine k e ≫ (fourierNegation k).left =
      puncturedEndToLine k e := by
  have h := congrArg (puncturedEndReflection k e ≫ ·)
    (puncturedEndReflection_comp_puncturedEndToLine k e)
  exact h.symm.trans (puncturedEndReflection_comp_self_assoc k e _)

end Reflection

end Langlands.Henniart.Laumon
