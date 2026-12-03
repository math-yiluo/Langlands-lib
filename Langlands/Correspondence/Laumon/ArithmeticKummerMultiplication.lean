import Langlands.Correspondence.Laumon.ArithmeticKummerLisse
import Langlands.Correspondence.Laumon.ArithmeticKummerProduct
import Langlands.Correspondence.Laumon.ArithmeticKummerPullback
import Langlands.Correspondence.Laumon.CondensedCharacterCoverAdjoint

/-! # Multiplicativity of the arithmetic Kummer line -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

section Sections

variable {Y : Scheme.{u}} [ConnectedSpace Y] {n : ℕ} [NeZero n] {ζ : Γ(Y, ⊤)}
  (hζ : ζ ^ n = 1) (ℓ : ℕ) [Fact ℓ.Prime] (hn : IsUnit (n : Γ(Y, ⊤)))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
  (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)

local notation "K(" a ", " χ ")" => condensedKummerLine (f := a) hζ ℓ χ

include hn s hprim in
/-- A chosen root of a unit trivializes its Kummer line by evaluation at the
corresponding section of the root cover. -/
theorem nonempty_iso_condensedKummerLine_of_root {f : Γ(Y, ⊤)} (hf : IsUnit f)
    {r : Γ(Y, ⊤)} (hr : r ^ n = f) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty (K(f, χ) ≅ condensedUnit 𝐐[ℓ] Y) := by
  let Q := kummerCoverOver Y n f
  let : Etale Q.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  have hr' : r ^ n = (𝟙 Y : Y ⟶ Y).appTop f := by
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, hr]
  let a : Over.mk (𝟙 Y) ⟶ Q :=
    Over.homMk (Scheme.kummerCoverLift (𝟙 Y) r hr') (Scheme.kummerCoverLift_comp_π _ _ _)
  let m := (upperStar 𝐐[ℓ] (𝟙 Y)).map
      (image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom ≫ condensedPull 𝐐[ℓ] a) ≫
    (upperStarLowerStarAdjunction 𝐐[ℓ] (𝟙 Y)).counit.app (condensedUnit 𝐐[ℓ] Y)
  have : IsIso m := isIso_character_coverMapAdjoint 𝐐[ℓ] a (ZMod n)
    (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
    (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim)
  exact ⟨((upperStarId 𝐐[ℓ] Y).app (K(f, χ))).symm ≪≫ asIso m⟩

include hn s hprim in
/-- The Kummer line of the product of two units is the tensor product of their
lines with the same character. -/
theorem nonempty_iso_condensedKummerLine_mul {f : Γ(Y, ⊤)} (hf : IsUnit f)
    (g : Γ(Y, ⊤)ˣ) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty (K(f * (g : Γ(Y, ⊤)), χ) ≅ K(f, χ) ⊗ K((g : Γ(Y, ⊤)), χ)) := by
  have hdiv : f * (g : Γ(Y, ⊤)) * (↑g⁻¹ : Γ(Y, ⊤)) = f := by
    rw [mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨e₁⟩ := nonempty_iso_condensedKummerLine_quotient hζ ℓ hn (hf.mul g.isUnit) s hprim g χ
  obtain ⟨e₂⟩ := nonempty_iso_condensedKummerLine_quotient hζ ℓ hn g.isUnit s hprim g χ
  obtain ⟨e₀⟩ := nonempty_iso_condensedKummerLine_of_root hζ ℓ hn s hprim isUnit_one
    (one_pow n : (1 : Γ(Y, ⊤)) ^ n = 1) χ
  have e₁' : K(f * (g : Γ(Y, ⊤)), χ) ⊗ K((g : Γ(Y, ⊤)), χ⁻¹) ≅ K(f, χ) := by
    simpa only [hdiv] using e₁
  have e₂' : K((g : Γ(Y, ⊤)), χ) ⊗ K((g : Γ(Y, ⊤)), χ⁻¹) ≅ K(1, χ) := by
    simpa only [Units.mul_inv] using e₂
  let c : K((g : Γ(Y, ⊤)), χ⁻¹) ⊗ K((g : Γ(Y, ⊤)), χ) ≅ 𝟙_ _ :=
    β_ _ _ ≪≫ e₂' ≪≫ e₀
  exact ⟨(ρ_ _).symm ≪≫ tensorIso (Iso.refl _) c.symm ≪≫
    (α_ _ _ _).symm ≪≫ tensorIso e₁' (Iso.refl _)⟩

end Sections

section Pullback

set_option autoImplicit false

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k}

variable {X : Over (Spec (CommRingCat.of k))} [ConnectedSpace X.left]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

set_option maxHeartbeats 800000 in
private theorem nonempty_iso_pullback_kummerLine (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (g : X ⟶ fourierPuncturedLine k) (s : Spec (.of Ω) ⟶ X.left)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((upperStar 𝐐[ℓ] g.left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedKummerLine (f := g.left.appTop (puncturedCoordinate k))
          (kummerConstantRoot_pow X hζ₀) ℓ χ)) := by
  let U := fourierPuncturedLine k
  have h := kummerConstantRoot_map g ζ₀
  have hp : g.left.appTop (kummerConstantRoot U ζ₀) ^ n = 1 :=
    h.symm ▸ kummerConstantRoot_pow X hζ₀
  obtain ⟨e⟩ := nonempty_iso_derivedUpperStar_condensedKummerLine
    (kummerConstantRoot_pow U hζ₀) ℓ g.left (kummerExponent_isUnit_section U hζ₀)
    (gmCoordinate_isUnit k) hp s
    (kummerConstantRoot_isPrimitiveRoot U (s ≫ g.left) hζ₀) χ
  rw [kummerLine_eq_condensedKummerLine]
  have compareRoots {a b : Γ(X.left, ⊤)} (ha : a ^ n = 1) (hb : b ^ n = 1) (hab : a = b) :
      condensedKummerLine (f := g.left.appTop (puncturedCoordinate k)) ha ℓ χ =
        condensedKummerLine (f := g.left.appTop (puncturedCoordinate k)) hb ℓ χ := by
    subst b
    rfl
  have he := compareRoots hp (kummerConstantRoot_pow X hζ₀) h
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (eqToIso he)⟩

set_option maxHeartbeats 800000 in
/-- If the multiplicative coordinate of a map is the product of those of two other maps,
its derived Kummer pullback is the tensor product of their derived Kummer pullbacks. -/
theorem nonempty_iso_pullback_kummerLine_mul (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (f g h : X ⟶ fourierPuncturedLine k) (s : Spec (.of Ω) ⟶ X.left)
    (w : f.left.appTop (puncturedCoordinate k) =
      g.left.appTop (puncturedCoordinate k) * h.left.appTop (puncturedCoordinate k))
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((upperStar 𝐐[ℓ] f.left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (upperStar 𝐐[ℓ] g.left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ⊗
      (upperStar 𝐐[ℓ] h.left).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ))) := by
  let hζ := kummerConstantRoot_pow X hζ₀
  let hn := kummerExponent_isUnit_section X hζ₀
  let hprim := kummerConstantRoot_isPrimitiveRoot X s hζ₀
  let z := puncturedCoordinate k
  have hg : IsUnit (g.left.appTop z) := (gmCoordinate_isUnit k).map g.left.appTop.hom
  have hh : IsUnit (h.left.appTop z) := (gmCoordinate_isUnit k).map h.left.appTop.hom
  obtain ⟨ef⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ f s χ
  obtain ⟨eg⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ g s χ
  obtain ⟨eh⟩ := nonempty_iso_pullback_kummerLine k ℓ n hζ₀ h s χ
  obtain ⟨em⟩ := nonempty_iso_condensedKummerLine_mul hζ ℓ hn s hprim hg hh.unit χ
  have em' : (condensedKummerLine (f := f.left.appTop z) hζ ℓ χ) ≅
      (condensedKummerLine (f := g.left.appTop z) hζ ℓ χ) ⊗
        (condensedKummerLine (f := h.left.appTop z) hζ ℓ χ) := by
    have hval : (↑hh.unit : Γ(X.left, ⊤)) = h.left.appTop z := hh.unit_spec
    rw [hval] at em
    rw [w]
    exact em
  have hfree := isLocallyFree_condensedKummerLine hζ ℓ hn hg s hprim χ
  exact ⟨ef ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso em' ≪≫
    (hfree.singleFunctorTensorObjIso _ 0).symm ≪≫ tensorIso eg.symm eh.symm⟩

end Pullback

end Langlands.Henniart.Laumon
