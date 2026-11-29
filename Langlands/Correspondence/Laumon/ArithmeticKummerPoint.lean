import Langlands.Correspondence.Laumon.ArithmeticFourierTwistedCompact
import Langlands.Correspondence.Laumon.ArithmeticKummerHomothety
import WeilConjectures.TraceFormula.Dualizing

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

/-- A module whose cover adjoint on an étale-type cover `Q` is an isomorphism pulls back to the
regular module along every morphism that factors through `Q`. -/
private def regularIsoOfCoverAdjoint
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Y : Scheme.{u}} (Q : Over Y)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (i : M ⟶ (CondensedRing.lowerStar Λ Q.hom).obj (condensedUnit Λ Q.left))
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left)))
    {X : Scheme.{u}} (t : X ⟶ Q.left) :
    (CondensedRing.upperStar Λ (t ≫ Q.hom)).obj M ≅
      CategoryTheory.Mod.regular (condensedRingObj Λ X) :=
  (CondensedRing.upperStarComp Λ t Q.hom).app M ≪≫
    (CondensedRing.upperStar Λ t).mapIso (@asIso _ _ _ _ _ hi) ≪≫
    CondensedRing.upperStarObjRegularIso Λ t

section RootPullback

variable {Y : Scheme.{u}} [ConnectedSpace Y] {n : ℕ} [NeZero n] {f ζ : Γ(Y, ⊤)}

/-- The pullback of the Kummer line of `f` along a morphism that factors through the cover of
`n`-th roots of `f` is the regular module. -/
def condensedKummerLinePullbackIso (hζ : ζ ^ n = 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hn : IsUnit (n : Γ(Y, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hprim : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    {X : Scheme.{u}} (t : X ⟶ (kummerCoverOver Y n f).left) :
    (CondensedRing.upperStar 𝐐[ℓ] (t ≫ (kummerCoverOver Y n f).hom)).obj
        (condensedKummerLine (f := f) hζ ℓ χ) ≅
      CategoryTheory.Mod.regular (condensedRingObj 𝐐[ℓ] X) := by
  let : Etale (kummerCoverOver Y n f).hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  exact regularIsoOfCoverAdjoint 𝐐[ℓ] (kummerCoverOver Y n f)
    (image.ι (condensedKummerProjector (f := f) hζ ℓ χ).asHom)
    (isIso_character_coverAdjoint_over 𝐐[ℓ] (kummerCoverOver Y n f) (ZMod n)
      (kummerCoverAction hζ) (condensedKummerCharacter ℓ χ)
      (isUnit_kummerCharacterOrder (n := n) ℓ) (kummerCover_split hζ hn hf s hprim)) t

end RootPullback

/-- A morphism followed by a monomorphism is the pullback of their composite along the
monomorphism. -/
theorem isPullback_id_of_mono {C : Type*} [Category C] {X Y Z : C} (a : X ⟶ Y) (i : Y ⟶ Z)
    [Mono i] : IsPullback a (𝟙 X) i (a ≫ i) := by
  have h₁ : IsPullback a (𝟙 X) (𝟙 Y) a := IsPullback.of_vert_isIso ⟨by simp⟩
  have h₂ : IsPullback (𝟙 Y) (𝟙 Y) i i := IsKernelPair.id_of_mono i
  simpa using h₁.paste_horiz h₂

private def liftBasicOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤))
    (ha : IsUnit (f.appTop a)) : X ⟶ (Y.basicOpen a).toScheme :=
  IsOpenImmersion.lift _ f (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ f ⁻¹ᵁ (Y.basicOpen a)
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ ha]
    trivial)

private theorem liftBasicOpen_fac {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤))
    (ha : IsUnit (f.appTop a)) : liftBasicOpen f a ha ≫ (Y.basicOpen a).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

variable (k : Type u) [Field k]

local notation "j" => fourierPuncturedInclusion k
local notation "r" => fourierNegativeOnePoint k

private def negativeOneHom : Spec (CommRingCat.of k) ⟶ affineLine k :=
  (fourierNegativeOnePoint k).left

private theorem negativeOneHom_appTop_coord :
    (negativeOneHom k).appTop (lineCoordinate k) = (Scheme.ΓSpecIso (.of k)).inv.hom (-1) :=
  fourierNegativeOnePoint_appTop_coord k

private def negativeOnePuncturedHom :
    Spec (CommRingCat.of k) ⟶ ((affineLine k).basicOpen (lineCoordinate k)).toScheme :=
  liftBasicOpen (negativeOneHom k) (lineCoordinate k) (by
    rw [negativeOneHom_appTop_coord]
    exact (isUnit_one.neg).map _)

private theorem negativeOnePuncturedHom_fac :
    negativeOnePuncturedHom k ≫ ((affineLine k).basicOpen (lineCoordinate k)).ι =
      negativeOneHom k :=
  liftBasicOpen_fac _ _ _

/-- The rational point `-1` of the punctured line. -/
def fourierNegativeOnePuncturedPoint : fourierBase k ⟶ fourierPuncturedLine k :=
  Over.homMk (U := fourierBase k) (V := fourierPuncturedLine k) (negativeOnePuncturedHom k) (by
    change negativeOnePuncturedHom k ≫ ((affineLine k).basicOpen (lineCoordinate k)).ι ≫
      affineLine k ↘ Spec (.of k) = 𝟙 _
    rw [← Category.assoc, negativeOnePuncturedHom_fac]
    exact Over.w (fourierNegativeOnePoint k))

local notation "r'" => fourierNegativeOnePuncturedPoint k

theorem fourierNegativeOnePuncturedPoint_comp : r' ≫ j = r :=
  Over.OverMorphism.ext (negativeOnePuncturedHom_fac k)

theorem fourierNegativeOnePuncturedPoint_appTop_coord :
    (r').left.appTop (puncturedCoordinate k) = (Scheme.ΓSpecIso (.of k)).inv.hom (-1) := by
  change (negativeOnePuncturedHom k).appTop
    (((affineLine k).basicOpen (lineCoordinate k)).ι.appTop (lineCoordinate k)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, negativeOnePuncturedHom_fac]
  exact negativeOneHom_appTop_coord k

private instance : Mono (fourierPuncturedInclusion k) := by
  have : Mono (fourierPuncturedInclusion k).left :=
    inferInstanceAs (Mono ((affineLine k).basicOpen (lineCoordinate k)).ι)
  exact Over.mono_of_mono_left _

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The restriction to the point `-1` of the affine line of an extension by zero from the
punctured line is the restriction to the point `-1` of the punctured line. -/
def boundedConstructibleNegativeOnePointIso (K : Dᵇc((fourierPuncturedLine k).left)⟦𝐐[ℓ]⟧) :
    (boundedConstructibleUpperStar 𝐐[ℓ] ℓ r).obj
        ((boundedConstructibleLowerShriek ℓ j).obj K) ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ r').obj K := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have sq : IsPullback r' (𝟙 (fourierBase k)) j r := by
    rw [← fourierNegativeOnePuncturedPoint_comp]
    exact isPullback_id_of_mono r' j
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  exact (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app K ≪≫
    (boundedConstructibleLowerShriekId ℓ (fourierBase k)).app _

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "π" => (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :
  Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k))

private def geometricNegativeOneHom :
    Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ (fourierPuncturedLine k).left :=
  π ≫ (r').left

omit [Fintype k] [NeZero n] in
private theorem geometricNegativeOneHom_appTop_coord (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    ((Scheme.ΓSpecIso (.of (AlgebraicClosure k))).inv.hom z) ^ n =
      (geometricNegativeOneHom k).appTop (puncturedCoordinate k) := by
  let a : Spec (CommRingCat.of k) ⟶ (fourierPuncturedLine k).left := (r').left
  have h : a.appTop (puncturedCoordinate k) = (Scheme.ΓSpecIso (.of k)).inv.hom (-1) :=
    fourierNegativeOnePuncturedPoint_appTop_coord k
  change _ = (π ≫ a).appTop (puncturedCoordinate k)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h, ← map_pow, hz]
  simp only [map_neg, map_one]

/-- The lift of the geometric point `-1` to the Kummer cover given by an `n`-th root of `-1`. -/
private def geometricNegativeOneLift (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    Spec (CommRingCat.of (AlgebraicClosure k)) ⟶
      (kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)).left :=
  Scheme.kummerCoverLift (geometricNegativeOneHom k) _
    (geometricNegativeOneHom_appTop_coord k n z hz)

omit [Fintype k] in
private theorem geometricNegativeOneLift_comp (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    geometricNegativeOneLift k n z hz ≫
        (kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)).hom =
      geometricNegativeOneHom k :=
  Scheme.kummerCoverLift_comp_π _ _ _

omit [Fintype k] in
private theorem geometricNegativeOneHom_eq : π ≫ (r').left = geometricNegativeOneHom k := rfl

private def kummerPointIsoZ (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (CondensedRing.upperStar 𝐐[ℓ] (π ≫ (r').left)).obj (kummerLine k ℓ n hζ₀ χ) ≅
      (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneHom k)).obj (kummerLine k ℓ n hζ₀ χ) :=
  eqToIso (congrArg (fun a ↦ (CondensedRing.upperStar 𝐐[ℓ] a).obj (kummerLine k ℓ n hζ₀ χ))
    (geometricNegativeOneHom_eq k))

private def kummerPointIsoA (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneHom k)).obj (kummerLine k ℓ n hζ₀ χ) ≅
      (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneHom k)).obj
        (condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ) :=
  (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneHom k)).mapIso
    (eqToIso (kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ))

private def kummerPointIsoB (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneHom k)).obj
        (condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ) ≅
      (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneLift k n z hz ≫
        (kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)).hom)).obj
        (condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ) :=
  eqToIso (congrArg (fun a ↦ (CondensedRing.upperStar 𝐐[ℓ] a).obj
    (condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ))
    (geometricNegativeOneLift_comp k n z hz).symm)

set_option maxHeartbeats 4000000 in
private def kummerPointIsoC (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    (CondensedRing.upperStar 𝐐[ℓ] (geometricNegativeOneLift k n z hz ≫
        (kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)).hom)).obj
        (condensedKummerLine (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ χ) ≅
      CategoryTheory.Mod.regular
        (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k)))) :=
  condensedKummerLinePullbackIso (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀) ℓ
    (kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀) (show IsUnit (puncturedCoordinate k) from gmCoordinate_isUnit k)
    (puncturedLineOne k π)
    (kummerConstantRoot_isPrimitiveRoot (fourierPuncturedLine k) (puncturedLineOne k π) hζ₀) χ
    (geometricNegativeOneLift k n z hz)

/-- The pullback of the Kummer line to the geometric point `-1` of the punctured line is the
regular module, for a chosen `n`-th root `z` of `-1` in the algebraic closure. -/
def kummerLineGeometricNegativeOneIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    (CondensedRing.upperStar 𝐐[ℓ] (π ≫ (r').left)).obj (kummerLine k ℓ n hζ₀ χ) ≅
      CategoryTheory.Mod.regular
        (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k)))) :=
  kummerPointIsoZ k ℓ n hζ₀ χ ≪≫ kummerPointIsoA k ℓ n hζ₀ χ ≪≫ kummerPointIsoB k ℓ n hζ₀ χ z hz ≪≫
    kummerPointIsoC k ℓ n hζ₀ χ z hz

/-- The pullback to the algebraic closure of the restriction to the point `-1` of the extension
by zero of the Kummer line is the unit, for a chosen `n`-th root `z` of `-1`. -/
def geometricKummerNegativeOnePointIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    (CondensedRing.upperStar 𝐐[ℓ] π).leftDerivedFunctor.obj
        ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ r).obj ((boundedConstructibleLowerShriek ℓ j).obj
          (boundedConstructibleKummerLine k ℓ n hζ₀ χ))).obj ≅ 𝟙_ _ := by
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  exact (CondensedRing.upperStar 𝐐[ℓ] π).leftDerivedFunctor.mapIso
      ((boundedConstructible _).ι.mapIso (boundedConstructibleNegativeOnePointIso k ℓ K) ≪≫
        (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ r').app K) ≪≫
    ((leftDerivedUpperStarComp 𝐐[ℓ] π (r').left).app _).symm ≪≫
    (leftDerivedUpperStarIsoMapDerivedCategory 𝐐[ℓ] (π ≫ (r').left)).app _ ≪≫
    ((CondensedRing.upperStar 𝐐[ℓ] (π ≫ (r').left)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (kummerLineGeometricNegativeOneIso k ℓ n hζ₀ χ z hz) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

/-- The pullback to the algebraic closure of the restriction to the point `-1` of the extension
by zero of the Kummer line is isomorphic to the unit. -/
theorem nonempty_geometricKummerNegativeOnePointIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty ((CondensedRing.upperStar 𝐐[ℓ] π).leftDerivedFunctor.obj
        ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ r).obj ((boundedConstructibleLowerShriek ℓ j).obj
          (boundedConstructibleKummerLine k ℓ n hζ₀ χ))).obj ≅ 𝟙_ _) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure k) (NeZero.pos n)
  exact ⟨geometricKummerNegativeOnePointIso k ℓ n hζ₀ χ z hz⟩

end Langlands.Henniart.Laumon
