import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtension
import Langlands.Correspondence.Laumon.GmConstantSheaves
import Langlands.Galois.SepClosureExtension

/-!
# Base change of the end field along a finite extension of the ground field

The coefficientwise map of Laurent series carries the end field over `k` into the end field
over a field extension `k₁`; with its extension to the separable generic closures and the
restriction of automorphisms along it, it gives base-change data in the sense of
`IsEndGaloisBaseChange` (`exists_isEndGaloisBaseChange`). For every map of end fields acting
coefficientwise, the punctured end traits and `gmBaseChange` form a commutative square
(`puncturedEndToGm_comp_gmBaseChange_of_coefficients`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

section Laurent

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

theorem laurentSeriesMap_apply (x : LaurentSeries k) :
    laurentSeriesMap k k₁ x = x.map (algebraMap k k₁) := rfl

/-- The coefficientwise map `k(t) → k₁(t)` of rational functions. -/
def ratFuncMapOfFractionRing : RatFunc k →+* RatFunc k₁ :=
  IsFractionRing.lift (A := k[X]) (K := RatFunc k)
    (g := (algebraMap k₁[X] (RatFunc k₁)).comp (mapRingHom (algebraMap k k₁)))
    ((IsFractionRing.injective k₁[X] (RatFunc k₁)).comp
      (map_injective _ (algebraMap k k₁).injective))

theorem ratFuncMapOfFractionRing_algebraMap (p : k[X]) :
    ratFuncMapOfFractionRing k k₁ (algebraMap k[X] (RatFunc k) p) =
      algebraMap k₁[X] (RatFunc k₁) (p.map (algebraMap k k₁)) :=
  IsFractionRing.lift_algebraMap _ _

/-- The coefficientwise maps of rational functions and of Laurent series are compatible with the
inclusions `k(t) ⊆ k((t))`. -/
theorem laurentSeriesMap_comp_ratFuncMapOfFractionRing :
    (laurentSeriesMap k k₁).comp (algebraMap (RatFunc k) (LaurentSeries k)) =
      (algebraMap (RatFunc k₁) (LaurentSeries k₁)).comp (ratFuncMapOfFractionRing k k₁) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors k[X]) ?_
  rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ratFuncMapOfFractionRing_algebraMap,
      Polynomial.map_C, ← IsScalarTower.algebraMap_apply]
    ext n
    simp [laurentSeriesMap_apply]
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ratFuncMapOfFractionRing_algebraMap,
      Polynomial.map_X, RatFunc.algebraMap_X,
      IsScalarTower.algebraMap_apply k[X] (RatFunc k) (LaurentSeries k), RatFunc.algebraMap_X]
    change laurentSeriesMap k k₁ ((RatFunc.X : RatFunc k) : LaurentSeries k) =
      ((RatFunc.X : RatFunc k₁) : LaurentSeries k₁)
    rw [RatFunc.coe_X, RatFunc.coe_X]
    ext n
    simp only [laurentSeriesMap_apply, HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp

end Laurent

section EndField

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

theorem coe_endFieldMap (a : endField k) :
    ((endFieldMap k k₁ a : endField k₁) : LaurentSeries k₁) =
      (a : LaurentSeries k).map (algebraMap k k₁) := rfl

/-- **Base-change data exist.** The coefficientwise map of end fields, an extension of it to the
separable generic closures (`Langlands.FieldTheory.sepClosureMap`) and the restriction of
automorphisms along that extension (`Langlands.FieldTheory.sepClosureRes`) are compatible
base-change data. -/
theorem exists_isEndGaloisBaseChange :
    ∃ j ι res, IsEndGaloisBaseChange k k₁ j ι res :=
  ⟨endFieldMap k k₁, Langlands.FieldTheory.sepClosureMap (endFieldMap k k₁),
    Langlands.FieldTheory.sepClosureRes (endFieldMap k k₁), coe_endFieldMap k k₁,
    Langlands.FieldTheory.sepClosureMap_algebraMap _,
    Langlands.FieldTheory.sepClosureMap_sepClosureRes _,
    Langlands.FieldTheory.continuous_sepClosureRes _⟩

end EndField

section Square

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

omit [Algebra k k₁] in
/-- The constants of the end field, as Laurent series, are the constant series. -/
theorem coe_endConstant (c : k) :
    ((((endRing k).subtype.comp (endConstantHom k)) c : endField k) : LaurentSeries k) =
      HahnSeries.C c :=
  (algebraMap_ratFunc_algebraMap k c).trans (HahnSeries.ofPowerSeries_C c)

omit [Algebra k k₁] in
/-- The uniformizer of the end field, as a Laurent series, is `t`. -/
theorem coe_endUniformizer_laurentSeries (e : FourierEnd) :
    (((endUniformizer k e : endRing k) : endField k) : LaurentSeries k) = HahnSeries.single 1 1 :=
  (algebraMap_ratFunc_X k).trans HahnSeries.ofPowerSeries_X

variable {k k₁}

/-- A map of end fields acting coefficientwise on Laurent series is compatible with the constants. -/
theorem endConstant_comp_of_coe {j : endField k →+* endField k₁}
    (hj : ∀ a : endField k, ((j a : endField k₁) : LaurentSeries k₁) =
      (a : LaurentSeries k).map (algebraMap k k₁)) :
    ((endRing k₁).subtype.comp (endConstantHom k₁)).comp (algebraMap k k₁) =
      j.comp ((endRing k).subtype.comp (endConstantHom k)) := by
  refine RingHom.ext fun c => Subtype.val_injective ?_
  change ((((endRing k₁).subtype.comp (endConstantHom k₁)) (algebraMap k k₁ c) : endField k₁) :
    LaurentSeries k₁) = ((j (((endRing k).subtype.comp (endConstantHom k)) c) : endField k₁) :
      LaurentSeries k₁)
  rw [hj, coe_endConstant, coe_endConstant]
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  split_ifs <;> simp

/-- A map of end fields acting coefficientwise on Laurent series carries the coordinate of the
line to the coordinate of the line. -/
theorem endLineCoordinate_of_coe {j : endField k →+* endField k₁}
    (hj : ∀ a : endField k, ((j a : endField k₁) : LaurentSeries k₁) =
      (a : LaurentSeries k).map (algebraMap k k₁)) (e : FourierEnd) :
    j (endLineCoordinate k e) = endLineCoordinate k₁ e := by
  have ht : j ((endUniformizer k e : endRing k) : endField k) =
      ((endUniformizer k₁ e : endRing k₁) : endField k₁) := by
    apply Subtype.val_injective
    rw [hj, coe_endUniformizer_laurentSeries, coe_endUniformizer_laurentSeries]
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [endLineCoordinate, endLineCoordinate, map_zpow₀, ht]

omit [Algebra k k₁] in
private theorem specMap_appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have h := congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.comp_apply] at h
  exact h.symm

omit [Algebra k k₁] in
/-- The coordinate of the line pulls back to `t ^ ε` on the punctured end trait. -/
theorem puncturedEndToLine_appTop_coord (k : Type u) [Field k] (e : FourierEnd) (i : PUnit) :
    (puncturedEndToLine k e).appTop (AffineSpace.coord (Spec (.of k)) i) =
      (Scheme.ΓSpecIso (.of (endField k))).inv (endLineCoordinate k e) := by
  rw [puncturedEndToLine, affineLine.isoSpecPolynomial_inv, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, specMap_appTop_ΓSpecIso_inv,
    specMap_appTop_ΓSpecIso_inv]
  congr 1
  simp

/-- **The base change square.** For a map of end fields acting coefficientwise on Laurent series,
the punctured end trait over `k₁` maps to `𝔾_{m,k}` either through `𝔾_{m,k₁}` or through the
punctured end trait over `k`. -/
theorem puncturedEndToGm_comp_gmBaseChange_of_coefficients (e : FourierEnd) {j : endField k →+* endField k₁}
    (hj : ∀ a : endField k, ((j a : endField k₁) : LaurentSeries k₁) =
      (a : LaurentSeries k).map (algebraMap k k₁)) :
    puncturedEndToGm k₁ e ≫ gmBaseChange k k₁ =
      Spec.map (CommRingCat.ofHom j) ≫ puncturedEndToGm k e := by
  rw [← cancel_mono (gmOpen k).ι]
  simp only [gmBaseChange, puncturedEndToGm, Category.assoc, IsOpenImmersion.lift_fac,
    IsOpenImmersion.lift_fac_assoc]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, lineBaseChange, AffineSpace.map_over, ← Category.assoc,
      puncturedEndToLine_comp_structure, Category.assoc, puncturedEndToLine_comp_structure,
      puncturedEndToBase, puncturedEndToBase, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, endConstant_comp_of_coe hj]
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, lineBaseChange, AffineSpace.map_appTop_coord,
      puncturedEndToLine_appTop_coord, puncturedEndToLine_appTop_coord,
      specMap_appTop_ΓSpecIso_inv]
    exact congrArg _ (endLineCoordinate_of_coe hj e).symm

end Square

end Langlands.Henniart.Laumon
