import Langlands.Correspondence.Laumon.ArithmeticKummerLisse
import Langlands.Correspondence.Laumon.ArithmeticKummerProduct
import Langlands.Correspondence.Laumon.ArithmeticKummerPullback

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

private theorem condensedKummerLine_congr {Y : Scheme.{u}} {n : ℕ} [NeZero n]
    {f f' ζ ζ' : Γ(Y, ⊤)} (hf : f = f') (hζ : ζ = ζ')
    (hz : ζ ^ n = 1) (hz' : ζ' ^ n = 1) (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedKummerLine (f := f) hz ℓ χ = condensedKummerLine (f := f') hz' ℓ χ := by
  subst f' ζ'
  rfl

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "U" => fourierPuncturedLine k
local notation "P" => puncturedProductOver k
local notation "x" => puncturedProductFirst k
local notation "t" => puncturedProductSecond k
local notation "z" => puncturedProductMultiplication k
local notation "a" => puncturedCoordinate k

private theorem nonempty_iso_pullback_kummerLine {X : Over Specₖ} [ConnectedSpace X.left]
    (g : X ⟶ U) (s : Spec (.of (AlgebraicClosure k)) ⟶ X.left)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] g.left).leftDerivedFunctor.obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedKummerLine (f := g.left.appTop a) (kummerConstantRoot_pow X hζ₀) ℓ χ)) := by
  let hζ := kummerConstantRoot_pow U hζ₀
  have hm := kummerConstantRoot_map g ζ₀
  have hζ' : g.left.appTop (kummerConstantRoot U ζ₀) ^ n = 1 :=
    hm.symm ▸ kummerConstantRoot_pow X hζ₀
  obtain ⟨e⟩ := nonempty_iso_derivedUpperStar_condensedKummerLine hζ ℓ g.left
    (kummerExponent_isUnit_section U hζ₀) (gmCoordinate_isUnit k) hζ' s
    (kummerConstantRoot_isPrimitiveRoot U (s ≫ g.left) hζ₀) χ
  have he := condensedKummerLine_congr (rfl : g.left.appTop a = _) hm hζ'
    (kummerConstantRoot_pow X hζ₀) ℓ χ
  rw [kummerLine_eq_condensedKummerLine]
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (eqToIso he)⟩

private abbrev puncturedProductGeometricPoint : Spec (.of (AlgebraicClosure k)) ⟶ (P).left :=
  puncturedProductOne k (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

private theorem nonempty_iso_single_condensedKummerLine_homothety
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj
        (condensedKummerLine (f := (z).left.appTop a) (kummerConstantRoot_pow P hζ₀) ℓ χ) ⊗
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedKummerLine (f := (t).left.appTop a) (kummerConstantRoot_pow P hζ₀) ℓ χ⁻¹) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedKummerLine (f := (x).left.appTop a) (kummerConstantRoot_pow P hζ₀) ℓ χ)) := by
  let hζ := kummerConstantRoot_pow P hζ₀
  let hq := kummerExponent_isUnit_section P hζ₀
  let s := puncturedProductGeometricPoint k
  let hs := kummerConstantRoot_isPrimitiveRoot P s hζ₀
  let uf : IsUnit ((z).left.appTop a) := (gmCoordinate_isUnit k).map (z).left.appTop.hom
  let ug : IsUnit ((t).left.appTop a) := (gmCoordinate_isUnit k).map (t).left.appTop.hom
  let g := ug.unit
  have hg : (g : Γ((P).left, ⊤)) = (t).left.appTop a := ug.unit_spec
  have hf : (z).left.appTop a * (↑g⁻¹ : Γ((P).left, ⊤)) = (x).left.appTop a := by
    have h : (z).left.appTop a = (x).left.appTop a * (t).left.appTop a :=
      puncturedProductMul_appTop k
    rw [h, ← hg, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨e⟩ := nonempty_iso_condensedKummerLine_quotient hζ ℓ hq uf s hs g χ
  have hfree := isLocallyFree_condensedKummerLine hζ ℓ hq uf s hs χ
  have e₁ := condensedKummerLine_congr hg.symm rfl hζ hζ ℓ χ⁻¹
  have e₂ := condensedKummerLine_congr hf rfl hζ hζ ℓ χ
  exact ⟨hfree.singleFunctorTensorObjIso _ 0 ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (tensorIso (Iso.refl _) (eqToIso e₁) ≪≫ e ≪≫ eqToIso e₂)⟩

/-- The pulled-back Kummer line of `x` equals the tensor of the Kummer line
of `xt` and the inverse-character line of `t`, as arithmetic complexes. -/
theorem nonempty_iso_kummerLine_homothety (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] (x).left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (CondensedRing.upperStar 𝐐[ℓ] (z).left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ⊗
      (CondensedRing.upperStar 𝐐[ℓ] (t).left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ⁻¹))) := by
  let s := puncturedProductGeometricPoint k
  obtain ⟨eₓ⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ x s χ
  obtain ⟨e_z⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ z s χ
  obtain ⟨eₜ⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ t s χ⁻¹
  obtain ⟨e⟩ := nonempty_iso_single_condensedKummerLine_homothety k ℓ n hζ₀ χ
  exact ⟨eₓ ≪≫ e.symm ≪≫ tensorIso e_z.symm eₜ.symm⟩

variable [Fact (ringChar k ≠ ℓ)]

/-- The Kummer line placed in degree zero as a bounded constructible complex. -/
def boundedConstructibleKummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (boundedConstructible (condensedRingObj 𝐐[ℓ] (U).left)).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ),
    boundedConstructible_singleFunctor_zero_obj 𝐐[ℓ] _
      (isLocallyFree_kummerLine k ℓ n hζ₀ χ).isConstructibleModuleObject⟩

theorem nonempty_iso_boundedConstructibleKummerLine_homothety
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ x).obj
        (boundedConstructibleKummerLine k ℓ n hζ₀ χ) ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ z).obj
        (boundedConstructibleKummerLine k ℓ n hζ₀ χ) ⊗
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ t).obj
        (boundedConstructibleKummerLine k ℓ n hζ₀ χ⁻¹)) := by
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  let K' := boundedConstructibleKummerLine k ℓ n hζ₀ χ⁻¹
  obtain ⟨e⟩ := nonempty_iso_kummerLine_homothety k ℓ n hζ₀ χ
  let eₓ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ x).app K
  let e_z := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ z).app K
  let eₜ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ t).app K'
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
    (eₓ ≪≫ e ≪≫ tensorIso e_z.symm eₜ.symm)⟩

end Langlands.Henniart.Laumon
