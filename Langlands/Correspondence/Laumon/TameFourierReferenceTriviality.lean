import Langlands.Correspondence.Laumon.ArithmeticGaussRank
import Langlands.Correspondence.Laumon.ArithmeticKummerPoint
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.EndKummerRestriction
import Langlands.Correspondence.Laumon.KummerGeometricPoint
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.TameUniformizer

/-!
# Trivializations of the local Fourier reference lines over the tame closure

The tame closure contains the algebraic constants and the prime-to-characteristic roots
of the uniformizer. These give unit trivializations of the constant, Tate, and Kummer–Gauss
complexes that occur in the local Fourier character formulas.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "K" => endField k
local notation "T" => endTameField k
local notation "Ω" => endGenericClosure k
local notation "A" => AlgebraicClosure k

/-- The tame closure as an algebra over the end field, the structure of an intermediate field
(`IntermediateField.algebra'`), named so that instance search finds it directly. -/
instance endTameFieldAlgebra : Algebra K T :=
  IntermediateField.algebra' (endTameField k)

/-- The generic-point map from the tame closure to the punctured end trait. -/
def tameEndPoint (e : FourierEnd) : Spec (.of T) ⟶ puncturedEnd k e :=
  Spec.map (CommRingCat.ofHom (algebraMap K T))

private theorem weaklyEtale_tameEndPoint (e : FourierEnd) : WeaklyEtale (tameEndPoint k e) := by
  have : Algebra.IsSeparable K Ω := IsSepClosure.separable
  have : Algebra.IndEtale K T := Algebra.IndEtale.of_isSeparable K T
  exact weaklyEtale_SpecMap_algebraMap

private theorem exists_uniformizer_root_tameEnd (e : FourierEnd) {n : ℕ} (hn : 0 < n)
    (hp : ¬ ringChar k ∣ n) :
    ∃ r : T, r ^ n = algebraMap K T ((endUniformizer k e : endRing k) : K) := by
  obtain ⟨r, hr⟩ := exists_endUniformizer_root k hn hp
  have hrT : r ∈ T := IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, hn, hp, hr⟩)
  exact ⟨⟨r, hrT⟩, Subtype.ext hr⟩

variable [Fintype k]

/-- A chosen embedding of the algebraic closure of the finite field in the tame closure. -/
def tameEndAlgebraicConstants : A →+* T :=
  letI := endConstantsAlgebra k
  letI := isAlgClosed_endConstants k
  let j : A →ₐ[k] endConstants k := IsAlgClosed.lift
  (((endConstants k).subtype).codRestrict T
    (fun z => endConstants_le_endTameField k z z.property)).comp j.toRingHom

private theorem tameEndAlgebraicConstants_comp :
    (tameEndAlgebraicConstants k).comp (algebraMap k A) =
      (algebraMap K T).comp ((endRing k).subtype.comp (endConstantHom k)) := by
  let _ := endConstantsAlgebra k
  have := isAlgClosed_endConstants k
  let j : A →ₐ[k] endConstants k := IsAlgClosed.lift
  exact RingHom.ext fun a => Subtype.ext
    (congrArg (fun z : endConstants k => (z : Ω)) (j.commutes a))

private theorem tameEndPoint_comp_base (e : FourierEnd) :
    tameEndPoint k e ≫ puncturedEndToBase k e =
      Spec.map (CommRingCat.ofHom (tameEndAlgebraicConstants k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [tameEndPoint, puncturedEndToBase, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, tameEndAlgebraicConstants_comp k]

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The degree-zero constant line becomes the unit over the tame closure. -/
def tameEndPullbackConstantIso (e : FourierEnd) :
    (L((tameEndPoint k e)^*⟦Λ⟧)).obj
      (lisseComplex ℓ (puncturedEnd k e) (LisseSheaf.unit ℓ)).obj ≅ 𝟙_ _ :=
  (L((tameEndPoint k e)^*⟦Λ⟧)).mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso (adicSheafEquivCondensedModTensorUnitIso ℓ _) ≪≫
        DerivedCategory.singleFunctorObjUnitIso _) ≪≫
    leftDerivedUpperStarUnitIso Λ (tameEndPoint k e)

/-- The algebraic constants in the tame closure trivialize Tate twists. -/
def tameEndPullbackTateTwistIso [Fact (ringChar k ≠ ℓ)] (e : FourierEnd) (d : ℤ) :
    (L((tameEndPoint k e)^*⟦Λ⟧)).obj (tateTwistDerived (puncturedEnd k e) ℓ d) ≅ 𝟙_ _ := by
  letI := weaklyEtale_tameEndPoint k e
  letI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  letI : NeZero (ℓ : A) :=
    ‹NeZero (ℓ : k)›.of_injective (algebraMap k A).injective
  exact leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed ℓ (tameEndPoint k e)
    (Spec.map (CommRingCat.ofHom (tameEndAlgebraicConstants k))) d

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

section KummerRoot

variable {n} (χ : AddChar (ZMod n) (PadicAlgCl ℓ))

local notation "𝔾" => Over.left (fourierPuncturedLine k)
local notation "𝔔" => kummerCoverOver (Over.left (fourierPuncturedLine k)) n (puncturedCoordinate k)
local notation "𝔎" => condensedKummerLine (f := puncturedCoordinate k)
  (puncturedRootOfUnity_pow k n hζ₀) ℓ χ

private def kummerLineChangeIsoOfLift {X : Scheme.{u}} (y : X ⟶ 𝔾) (t : X ⟶ (𝔔).left)
    (ht : t ≫ (𝔔).hom = y) :
    (CondensedRing.upperStar Λ y).obj (kummerLine k ℓ n hζ₀ χ) ≅
      (CondensedRing.upperStar Λ (t ≫ (𝔔).hom)).obj 𝔎 :=
  (CondensedRing.upperStar Λ y).mapIso
      (eqToIso (kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ)) ≪≫
    eqToIso (congrArg (fun g ↦ (CondensedRing.upperStar Λ g).obj 𝔎) ht.symm)

set_option maxHeartbeats 4000000 in
private def kummerLineTrivializationOfLift {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω') ⟶ 𝔾) {X : Scheme.{u}} (t : X ⟶ (𝔔).left) :
    (CondensedRing.upperStar Λ (t ≫ (𝔔).hom)).obj 𝔎 ≅
      Mod.regular (condensedRingObj Λ X) :=
  condensedKummerLinePullbackIso (f := puncturedCoordinate k)
    (puncturedRootOfUnity_pow k n hζ₀) ℓ
    (kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀)
    (show IsUnit (puncturedCoordinate k) from gmCoordinate_isUnit k)
    s (kummerConstantRoot_isPrimitiveRoot (fourierPuncturedLine k) s hζ₀) χ t

/-- A morphism to the punctured line along which the coordinate has an `n`-th root pulls the
degree-zero Kummer line back to the monoidal unit. The geometric point `s` only serves to see
that the constant root of unity stays primitive. -/
def derivedKummerLinePullbackIsoOfRoot {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω') ⟶ 𝔾) {X : Scheme.{u}} (y : X ⟶ 𝔾) (r : Γ(X, ⊤))
    (hr : r ^ n = y.appTop (puncturedCoordinate k)) :
    L((y)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      𝟙_ _ :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ y).app _ ≪≫
    ((CondensedRing.upperStar Λ y).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (kummerLineChangeIsoOfLift k ℓ hζ₀ χ y (Scheme.kummerCoverLift y r hr)
          (Scheme.kummerCoverLift_comp_π _ _ _) ≪≫
        kummerLineTrivializationOfLift k ℓ hζ₀ χ s _) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

end KummerRoot

omit [Fintype k] in
private theorem puncturedCoordinate_eq_gmCoordinate :
    puncturedCoordinate k = gmCoordinate k := rfl

omit [Fintype k] [NeZero n] in
/-- A ring homomorphism from the end field in which the uniformizer has an `n`-th root `r` gives
an `n`-th root of the coordinate along the corresponding morphism to the punctured line. -/
private theorem specMap_uniformizerToGm_root {B : Type u} [CommRing B] (ψ : K →+* B)
    (e : FourierEnd) (r : B) (hr : r ^ n = ψ ((endUniformizer k e : endRing k) : K)) :
    (Scheme.ΓSpecIso (.of B)).inv r ^ n =
      (Spec.map (CommRingCat.ofHom ψ) ≫ endUniformizerToGm k e).appTop
        (puncturedCoordinate k) := by
  rw [endUniformizerToGm, specMap_comp_gmSpecHom, puncturedCoordinate_eq_gmCoordinate,
    gmSpecHom_appTop_gmCoordinate, ← map_pow, hr]
  rfl

omit [Fintype k] [NeZero n] in
private theorem tameEndPoint_root (e : FourierEnd) (r : T)
    (hr : r ^ n = algebraMap K T ((endUniformizer k e : endRing k) : K)) :
    (Scheme.ΓSpecIso (.of T)).inv r ^ n =
      (tameEndPoint k e ≫ endUniformizerToGm k e).appTop (puncturedCoordinate k) :=
  specMap_uniformizerToGm_root k n (algebraMap K T) e r hr

/-- The geometric generic point of the punctured end trait, followed by the uniformizer
coordinate. -/
def endGenericUniformizerPoint (e : FourierEnd) : Spec (.of Ω) ⟶ (fourierPuncturedLine k).left :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ endUniformizerToGm k e

/-- A root `r` of the uniformizer in the tame closure gives a section of the Kummer cover, which
trivializes the Kummer line over the tame closure. -/
def tameEndPullbackKummerIsoOfRoot (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (r : T) (hr : r ^ n = algebraMap K T ((endUniformizer k e : endRing k) : K)) :
    (L((tameEndPoint k e)^*⟦Λ⟧)).obj
      (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj ≅ 𝟙_ _ :=
  haveI : IsSepClosed Ω := IsSepClosure.sep_closed K
  (L((tameEndPoint k e)^*⟦Λ⟧)).mapIso (endUniformizerKummerPullbackIso k ℓ n hζ₀ e χ).symm ≪≫
    (leftDerivedUpperStarComp Λ (tameEndPoint k e) (endUniformizerToGm k e)).symm.app _ ≪≫
    derivedKummerLinePullbackIsoOfRoot k ℓ hζ₀ χ (endGenericUniformizerPoint k e)
      (tameEndPoint k e ≫ endUniformizerToGm k e) ((Scheme.ΓSpecIso (.of T)).inv r)
      (tameEndPoint_root k n e r hr)

/-- The Kummer line becomes the unit over the tame closure. -/
theorem nonempty_tameEndPullbackKummerIso (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((L((tameEndPoint k e)^*⟦Λ⟧)).obj
      (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj ≅ 𝟙_ _) :=
  (exists_uniformizer_root_tameEnd k e (NeZero.pos n) fun h => (kummerExponent_isUnit hζ₀).ne_zero
    ((CharP.cast_eq_zero_iff k (ringChar k) n).2 h)).elim fun r hr =>
  ⟨tameEndPullbackKummerIsoOfRoot k ℓ n hζ₀ e χ r hr⟩

variable [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 600000 in
/-- Each Kummer–Gauss reference complex becomes the unit over the tame closure. -/
theorem nonempty_tameEndPullbackKummerGaussIso (e : FourierEnd)
    (χ χ' : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))
    (hχ' : χ' ≠ 1) (hψ : ψ ≠ 1) :
    Nonempty ((L((tameEndPoint k e)^*⟦Λ⟧)).obj
      (endKummerGaussComplex k ℓ n hζ₀ e χ χ' ψ) ≅ 𝟙_ _) := by
  let q := tameEndPoint k e
  let b := puncturedEndToBase k e
  let a := Spec.map (CommRingCat.ofHom (tameEndAlgebraicConstants k))
  let p := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let G := gaussLine k ℓ n hζ₀ χ' ψ
  let C := (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj
  refine (nonempty_tameEndPullbackKummerIso k ℓ n hζ₀ e χ).elim fun eK => ?_
  refine (nonempty_gaussLine_geometric_iso k ℓ n hζ₀ χ' ψ hψ hχ').elim fun eG => ?_
  have h : q ≫ b = a ≫ p := tameEndPoint_comp_base k e
  have eU : (L((q)^*⟦Λ⟧)).obj ((L((b)^*⟦Λ⟧)).obj G) ≅ 𝟙_ _ :=
    (leftDerivedUpperStarComp Λ q b).symm.app G ≪≫
      (leftDerivedUpperStarCompOfEq Λ h.symm).app G ≪≫
      (L((a)^*⟦Λ⟧)).mapIso (eG ≪≫ DerivedCategory.singleFunctorObjUnitIso _) ≪≫
      leftDerivedUpperStarUnitIso Λ a
  change Nonempty ((L((q)^*⟦Λ⟧)).obj (C ⊗ (L((b)^*⟦Λ⟧)).obj G) ≅ _)
  exact ⟨(Functor.Monoidal.μIso (L((q)^*⟦Λ⟧)) _ _).symm ≪≫ (eK ⊗ᵢ eU) ≪≫ λ_ _⟩

end Langlands.Henniart.Laumon
