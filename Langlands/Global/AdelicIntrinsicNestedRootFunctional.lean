import Langlands.Global.AdelicIntrinsicRelativeEisenstein
import Langlands.Global.AdelicIntrinsicLeviChamber
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.Global.AdelicIntertwiningInvertedRootReduction

/-! # Root forms for regularity of a relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)

local notation "M" => fam.M J
local notation "MG" => fam.l J ≫ fam.p J
local notation "lower" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I h
local notation "r" => intrinsicRootPresentation (fam := fam) h
set_option quotPrecheck false in
local notation "b" => (t.intrinsicPresentation h).ambientParabolicHom
private local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance : Mono (fam.torus J).hom.hom.left := (lower).maximalSplit.isSplitSubtorus.mono
private local instance : Fintype (relativeWeylGroup (lower).i) :=
  @Fintype.ofFinite _ ((lower).connectedReductive.finite_relativeWeylGroup _ (lower).maximalSplit)

omit [NumberField F] in
private theorem torus_comp_ambientParabolicHom :
    ((lower).torus L ≫ (lower).l L) ≫ b = fam.torus I ≫ fam.l I := by
  let t' := t.intrinsicPresentation h
  let : Mono (fam.p I).hom.hom := (fam.isCompatible I).parabolic.isClosedSubgroup.mono_overHom
  let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (inferInstance : Mono (fam.p I).hom.hom)
  apply (cancel_mono (fam.p I)).mp
  have hb : b ≫ fam.p I = (lower).p L ≫ MG := by
    change t'.ambientParabolicHom ≫ fam.p I = t'.p ≫ MG
    rw [← t'.inclusion_comp, ← Category.assoc, t'.ambientParabolicHom_comp, Category.assoc]
  have ht : ((lower).torus L ≫ (lower).l L) ≫ (lower).p L = fam.torus J := by
    have he := (lower).torus_comp L
    rw [← Category.assoc] at he
    exact he
  rw [Category.assoc _ b, hb, ← Category.assoc ((lower).torus L ≫ (lower).l L), ht,
    fam.torus_comp, Category.assoc, fam.torus_comp]

omit [NumberField F] in
/-- Restricting the ambient parameter to the intrinsic parabolic preserves its
restriction to the common maximal split torus. -/
theorem torusRestrictReal_ambientParabolicHom (x : RealCharacterParameter F (fam.P I)) :
    (lower).torusRestrictReal L (rationalCharacterRestrictReal b x) = fam.torusRestrictReal I x := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ =>
    let b' : (lower).P L ⟶ fam.P I := b
    let v : fam.T.toGrp ⟶ (lower).P L := (lower).torus L ≫ (lower).l L
    have he : v ≫ b' = fam.torus I ≫ fam.l I := t.torus_comp_ambientParabolicHom h
    change s ⊗ₜ[ℤ] characterRestrict v (characterRestrict b' χ) =
      s ⊗ₜ[ℤ] characterRestrict (fam.torus I ≫ fam.l I) χ
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, he]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Fintype (relativeWeylGroup fam.i)]

omit [NumberField F] in
/-- Along a root of the target Levi, its Weyl form on the common torus is a
positive multiple of the ambient Weyl form. The factor depends only on the root. -/
theorem exists_intrinsic_rootForm_factor
    (χ : relativeRoots (fam.torus J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vstar fam.T,
      (lower).torusForm x ((1 : ℝ) ⊗ₜ[ℤ] χ.val) =
        c * fam.torusForm x ((1 : ℝ) ⊗ₜ[ℤ] χ.val) := by
  let low := lower
  let : Fintype (relativeWeylGroup low.i) := inferInstanceAs (Fintype (relativeWeylGroup (lower).i))
  let z : Vstar fam.T := (1 : ℝ) ⊗ₜ[ℤ] χ.val
  have hroot : χ.val ∈ relativeRoots fam.i :=
    relativeRoots_subset_of_factor (fam.isRepresentedBy_standardLevi J)
      (fam.torus J) (fam.torus_comp J) χ.property
  let β : relativeRoots fam.i := ⟨χ.val, hroot⟩
  let χ' : relativeRoots low.i := χ
  have hsame := ArthurTruncation.sameTorus_realCoroot_eq
    fam.connectedReductive fam.maximalSplit MG (fam.torus_comp J)
    fam.coroots low.coroots χ β rfl
  have hpG : 0 < fam.torusForm z z :=
    fam.isWeylInvariantInnerProduct_torusForm.2.1 _
      (fam.coroots.one_tmul_ne_zero fam.i β)
  have hpM : 0 < low.torusForm z z :=
    low.isWeylInvariantInnerProduct_torusForm.2.1 _
      (low.coroots.one_tmul_ne_zero low.i χ')
  refine ⟨low.torusForm z z / fam.torusForm z z, div_pos hpM hpG, fun x => ?_⟩
  have hG := fam.coroots.coroot_mul_form fam.i fam.torusForm fam.isWeylInvariantInnerProduct_torusForm β x
  have hM := low.coroots.coroot_mul_form low.i low.torusForm low.isWeylInvariantInnerProduct_torusForm χ' x
  change pair fam.T x (fam.coroots.realCoroot β) * fam.torusForm z z = 2 * fam.torusForm x z at hG
  change pair fam.T x (low.coroots.realCoroot χ') * low.torusForm z z = 2 * low.torusForm x z at hM
  rw [show low.coroots.realCoroot χ' = fam.coroots.realCoroot β from hsame] at hM
  change low.torusForm x z = low.torusForm z z / fam.torusForm z z * fam.torusForm x z
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hpG.ne').mpr
  linear_combination (low.torusForm z z / 2) * hG - (fam.torusForm z z / 2) * hM

omit [Fintype (relativeWeylGroup fam.i)] in
/-- Intrinsic regularity is a system of inequalities on the common maximal
split torus, with the intrinsic Weyl form. -/
theorem isIntrinsicRegularParameter_iff (R : ℝ) (lam : ComplexCharacterParameter F (fam.P I)) :
    t.IsIntrinsicRegularParameter h R lam ↔
    ∀ χ ∈ positiveRelativeRoots (fam.torus J) fam.ν, (lower).f L ≫ χ ≠ 0 →
      R < (lower).torusForm (fam.torusRestrictReal I (parameterRealPart F (fam.P I) lam))
        ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
  let low := lower
  let : Fintype (relativeWeylGroup low.i) := inferInstanceAs (Fintype (relativeWeylGroup (lower).i))
  let : ∀ S, Mono (CommGroupScheme.groupHom (low.f S)).hom.hom.left :=
    fun S => (low.rootPresentation S).mono_groupHom_f
  let mu := parameterRestrict b lam
  have he (χ : characterLattice fam.T) :
      (low.rootPresentation L).realRootFunctional
        (low.isCompatible L).splitComponent.1.1.1 low.maximalSplit.isSplitSubtorus.1
        (low.f L ≫ χ) (parameterRealPart F (low.P L) mu) =
        low.torusForm (fam.torusRestrictReal I (parameterRealPart F (fam.P I) lam))
          ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
    rw [low.realRootFunctional_eq, show parameterRealPart F (low.P L) mu =
        rationalCharacterRestrictReal b (parameterRealPart F (fam.P I) lam) from
      parameterRealPart_pullback b lam]
    exact congrArg (fun x : Vstar fam.T => low.torusForm x ((1 : ℝ) ⊗ₜ[ℤ] χ))
      (t.torusRestrictReal_ambientParabolicHom h _)
  constructor
  · intro hreg χ hχ hn
    have hh := hreg (low.f L ≫ χ) ⟨hn, χ, hχ, rfl⟩
    rw [← he]
    exact hh
  · intro hreg α hα
    obtain ⟨hn, χ, hχ, hχeq⟩ := hα
    change (low.f L ≫ χ) = α at hχeq
    subst α
    change R < (low.rootPresentation L).realRootFunctional
      (low.isCompatible L).splitComponent.1.1.1 low.maximalSplit.isSplitSubtorus.1
      (low.f L ≫ χ) (parameterRealPart F (low.P L) mu)
    rw [he]
    exact hreg χ hχ hn

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
