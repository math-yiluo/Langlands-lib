import Langlands.Shimura.PEL.HarrisKottwitzCentralizerCocycle
import Langlands.GroupScheme.FieldPoints
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation

/-! # Local conjugacy and the centralizer Hasse kernel -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

namespace Langlands.GroupScheme

section BaseChange

variable {S S' : Scheme.{u}} {G I : GroupScheme S} {U : Over S}
  {x y : 𝟙_ (Over S) ⟶ G.X} {j : I ⟶ G}

/-- Triviality of the centralizer cocycle on an effective-epi cover after
base change is equivalent to conjugacy over the new base. -/
theorem centralizerCocycle_baseChange_isTrivial_iff
    (hj : (G.pointCentralizer x).IsRepresentedBy j)
    (g : U ⟶ G.X) (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g)
    (b : S' ⟶ S) (V : Over S') (r : (Over.map b).obj V ⟶ U) [EffectiveEpi V.hom] :
    ((centralizerCocycleOfConjugator hj g hg).baseChange b V r).IsTrivial ↔
      IsConj (toUnit (Over.mk b) ≫ x) (toUnit (Over.mk b) ≫ y) := by
  let G' := (GroupScheme.baseChange b).obj G
  let j' := (GroupScheme.baseChange b).map j
  let e := baseChangeBasePointsEquiv b G
  let x' := e.symm (toUnit (Over.mk b) ≫ x)
  let y' := e.symm (toUnit (Over.mk b) ≫ y)
  let g' := (baseChangePointsEquiv b G V).symm (r ≫ g)
  have hj' : (G'.pointCentralizer x').IsRepresentedBy j' := by
    have h := hj.baseChange b
    rw [pointCentralizer_baseChange] at h
    exact h
  have hsection (z : 𝟙_ (Over S) ⟶ G.X) :
      baseChangePointsEquiv b G V (toUnit V ≫ e.symm (toUnit (Over.mk b) ≫ z)) =
        toUnit ((Over.map b).obj V) ≫ z := by
    dsimp only [e]
    rw [baseChangePointsEquiv_toUnit_comp_symm, ← Category.assoc, comp_toUnit]
  have hg' : toUnit V ≫ y' = g'⁻¹ * (toUnit V ≫ x') * g' := by
    apply (baseChangePointsEquiv b G V).injective
    simp only [x', y', hsection, map_mul, map_inv, g', MulEquiv.apply_symm_apply]
    have h := congrArg (fun p : U ⟶ G.X => r ≫ p) hg
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit] using h
  have hvalues {Z : Over S'} (a c : Z ⟶ V) :
      ((centralizerCocycleOfConjugator hj g hg).baseChange b V r).toFun a c =
        (centralizerCocycleOfConjugator hj' g' hg').toFun a c := by
    let := hj'.1
    apply (cancel_mono j'.hom.hom).mp
    apply (baseChangePointsEquiv b G Z).injective
    rw [centralizerCocycleOfConjugator_apply]
    change baseChangePointsEquiv b G Z
      (_ ≫ ((Over.pullback b).mapGrp.map j).hom.hom) = _
    rw [baseChangePointsEquiv_comp, Cocycle.baseChange_toFun,
      centralizerCocycleOfConjugator_apply]
    simp only [map_mul, map_inv, baseChangePointsEquiv_naturality, g',
      MulEquiv.apply_symm_apply, Category.assoc]
  have h₁ : toUnit V ≫ x' = (1 : V ⟶ G'.X)⁻¹ * (toUnit V ≫ x') * 1 := by simp
  have htriv : (centralizerCocycleOfConjugator hj' 1 h₁).IsTrivial := by
    refine ⟨1, fun a c => ?_⟩
    let := hj'.1
    apply (cancel_mono j'.hom.hom).mp
    simp only [MonObj.comp_one, MonObj.one_comp, inv_one, mul_one,
      centralizerCocycleOfConjugator_apply]
  have hclass := centralizerCocycle_cohomologous_iff hj' 1 g' h₁ hg'
  constructor
  · intro h
    have ht := Cocycle.IsTrivial.of_toFun_eq (fun a c => (hvalues a c).symm) h
    have hc := hclass.mp (htriv.cohomologous ht)
    simpa only [x', y', MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
      e.toMonoidHom.map_isConj hc
  · intro h
    have hc : IsConj x' y' := e.symm.toMonoidHom.map_isConj h
    exact Cocycle.IsTrivial.of_toFun_eq hvalues
      (Cocycle.IsTrivial.of_cohomologous (hclass.mpr hc) htriv)

end BaseChange

local notation "closureCover(" k ")" => Over.mk (algebraBaseMap k (AlgebraicClosure k))

/-- Two rational sections are locally conjugate when their images are conjugate
in the points of the group over every completion. -/
def IsConjAtEveryPlace {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) : Prop :=
  ∀ v : Global.Place F,
    let T : Over (Spec (CommRingCat.of F)) :=
      Over.mk (algebraBaseMap F (Global.placeCompletion F v))
    IsConj (α := T ⟶ G.X) (toUnit T ≫ x) (toUnit T ≫ y)

/-- The centralizer cocycle of a geometric conjugator is locally trivial
exactly when the two rational sections are conjugate over each completion. -/
theorem centralizerCocycle_locallyTrivial_iff {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} {j : I ⟶ G}
    {x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hj : (G.pointCentralizer x).IsRepresentedBy j)
    (g : closureCover(F) ⟶ G.X)
    (hg : toUnit (closureCover(F)) ≫ y = g⁻¹ * (toUnit (closureCover(F)) ≫ x) * g) :
    Cocycle.LocallyTrivial (F := F) (centralizerCocycleOfConjugator hj g hg) ↔
      IsConjAtEveryPlace (F := F) x y := by
  let U := closureCover(F)
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let : Surjective U.hom := hs
  let : Flat U.hom := hf
  let : QuasiCompact U.hom := hq
  refine forall_congr' fun v => ?_
  let b := algebraBaseMap F (Global.placeCompletion F v)
  let V := (Over.pullback b).obj U
  let : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
  let : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
  let : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (pullback.snd U.hom b))
  let : EffectiveEpi V.hom := inferInstance
  exact centralizerCocycle_baseChange_isTrivial_iff hj g hg b V
    ((Over.mapPullbackAdj b).counit.app U)

private abbrev LocallyConjugateRepresentative {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) :=
  {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X //
    IsConjOnCover (closureCover(F)) x y ∧ IsConjAtEveryPlace (F := F) x y}

/-- Rational conjugacy classes in the geometric class that are conjugate to the
specified section over every completion. -/
def LocallyConjugateClasses {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) : Type u :=
  Quotient ((IsConj.setoid (𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X)).comap
    (Subtype.val : LocallyConjugateRepresentative (F := F) x → _))

/-- The everywhere locally conjugate fibre in the geometric class equals the
relative Hasse kernel of the centralizer inclusion. -/
def locallyConjugateClassesEquivRelativeHasseKernel {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} {j : I ⟶ G}
    {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hj : (G.pointCentralizer x).IsRepresentedBy j) :
    LocallyConjugateClasses (F := F) x ≃ NumberFieldHasseKernel.Relative (F := F) j := by
  let R := LocallyConjugateRepresentative (F := F) x
  let : EffectiveEpi (closureCover(F)).hom :=
    FieldPoints.effectiveEpi_specMap F (AlgebraicClosure F)
  let ξ (z : R) :=
    centralizerCocycleOfConjugator hj z.property.1.choose z.property.1.choose_spec
  let hξ (z : R) : Cocycle.LocallyTrivial (F := F) (ξ z) :=
    (centralizerCocycle_locallyTrivial_iff (F := F) hj _ z.property.1.choose_spec).mpr z.property.2
  let M₀ (z : R) : NumberFieldHasseKernel.Relative (F := F) j :=
    ⟨NumberFieldHasseKernel.mk (F := F) (ξ z) (hξ z), by
      rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff]
      exact isTrivial_map_centralizerCocycleOfConjugator hj _ z.property.1.choose_spec⟩
  have compare (y z : R) :
      (ξ y).Cohomologous (ξ z) ↔ IsConj y.val z.val :=
    centralizerCocycle_cohomologous_iff hj _ _ y.property.1.choose_spec z.property.1.choose_spec
  let M : LocallyConjugateClasses (F := F) x → NumberFieldHasseKernel.Relative (F := F) j :=
    Quotient.lift M₀ fun y z hyz => Subtype.ext (Quotient.sound ((compare y z).mpr hyz))
  refine Equiv.ofBijective M ⟨?_, ?_⟩
  · intro a b h
    revert h
    refine Quotient.inductionOn₂ a b fun y z he => ?_
    exact Quotient.sound ((compare y z).mp (Quotient.exact (congrArg Subtype.val he)))
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q fun ζ hζ => ?_
    change NumberFieldHasseKernel.map j (NumberFieldHasseKernel.mk (F := F) ζ.val ζ.property) =
      NumberFieldHasseKernel.trivial at hζ
    rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff] at hζ
    obtain ⟨g, hg⟩ := hζ
    obtain ⟨y, hy⟩ := exists_section_of_centralizer_coboundary hj ζ.val g hg
    have hcoh : (centralizerCocycleOfConjugator hj g hy).Cohomologous ζ.val := by
      apply Cocycle.cohomologous_of_toFun_eq
      intro Z a c
      let := hj.1
      apply (cancel_mono j.hom.hom).mp
      rw [centralizerCocycleOfConjugator_apply]
      exact (hg a c).symm
    have hloc : Cocycle.LocallyTrivial (F := F) (centralizerCocycleOfConjugator hj g hy) := by
      intro v
      exact Cocycle.IsTrivial.of_cohomologous (hcoh.symm.baseChange _ _ _) (ζ.property v)
    let z : R :=
      ⟨y, ⟨⟨g, hy⟩, (centralizerCocycle_locallyTrivial_iff (F := F) hj g hy).mp hloc⟩⟩
    refine ⟨Quotient.mk _ z, Subtype.ext (Quotient.sound ?_)⟩
    change (ξ z).Cohomologous ζ.val
    exact ((centralizerCocycle_cohomologous_iff hj _ _ z.property.1.choose_spec hy).mpr
      (IsConj.refl _)).trans hcoh

end Langlands.GroupScheme
