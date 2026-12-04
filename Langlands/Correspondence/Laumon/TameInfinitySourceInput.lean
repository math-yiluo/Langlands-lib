import Langlands.Correspondence.Laumon.ArithmeticKummerLisse
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import Langlands.Correspondence.Laumon.TameInfinityChartOpen

/-!
# The inverted Kummer input on the affine source line

On the overlap of the two source charts the Kummer sheaf of `t` is the pullback along
inversion of the Kummer sheaf of the punctured line's coordinate. Its extension by zero is a
bounded constructible input for the Fourier kernel, with lisse cohomology on the punctured line.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U" => gmOpen k
local notation "J" => Scheme.Opens.ι U
local notation "r" => gmCoordinateInversion k
local notation "A" => fourierLine k

/-- The punctured affine line, as an open of the affine source line, is locally of finite type
over the base field. -/
instance tameInfinitySourceOpen_locallyOfFiniteType : LocallyOfFiniteType (openOver A U).hom :=
  inferInstanceAs (LocallyOfFiniteType (gmStructure k))

/-- The punctured affine line, as an open of the affine source line, is quasi-compact over the
base field. -/
instance tameInfinitySourceOpen_quasiCompact : QuasiCompact (openOver A U).hom :=
  inferInstanceAs (QuasiCompact (gmStructure k))

/-- The punctured affine line, as an open of the affine source line, is separated over the
base field. -/
instance tameInfinitySourceOpen_isSeparated : IsSeparated (openOver A U).hom :=
  inferInstanceAs (IsSeparated ((gmOpen k).ι ≫ (affineLine k ↘ Spec (.of k))))

private abbrev inverseKummerModule :=
  (CondensedRing.upperStar Λ r).obj (kummerLine k ℓ n hζ₀ χ)

/-- The Kummer line pulled back under inversion, expressed as a lisse adic sheaf. -/
def tameInfinityInverseKummerLisse : ProEtale.LisseSheaf ℓ U :=
  ⟨(adicSheafEquivCondensedMod ℓ U).inverse.obj (inverseKummerModule k ℓ n hζ₀ χ),
    isAdicLisseSheaf_inverse_obj_of_isLocallyFree
      ((isLocallyFree_kummerLine k ℓ n hζ₀ χ).upperStar Λ r)⟩

local notation "F" => tameInfinityInverseKummerLisse k ℓ n hζ₀ χ

/-- The extension by zero of the inverted Kummer line to the affine source line. -/
def tameInfinitySourceInput : Dᵇc((fourierLine k).left)⟦Λ⟧ :=
  zeroExtendedLisse k ℓ A U F

local notation "K" => tameInfinitySourceInput k ℓ n hζ₀ χ

/-- The cohomology sheaves of the affine source input are lisse on the punctured line. -/
theorem isAdicLisseSheaf_tameInfinitySourceInput (i : ℤ) :
    IsAdicLisseSheaf ((J)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierLine k).left K i)) :=
  isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ A U F i

/-- The restriction to the punctured line of the source input is the derived inverse image of
the Kummer line along inversion. -/
def tameInfinitySourceInputRestrictionIso :
    L((J)^*⟦Λ⟧).obj (K).obj ≅
      L((r)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) :=
  ((boundedConstructibleUpperStarCompatibility Λ ℓ (openOverHom A U)).app K).symm ≪≫
    (boundedConstructible _).ι.mapIso (zeroExtendedLisseRestrictionIso k ℓ A U F) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicSheafEquivCondensedMod ℓ U).counitIso.app (inverseKummerModule k ℓ n hζ₀ χ)) ≪≫
    (((leftDerivedUpperStarIsoMapDerivedCategory Λ r).app _) ≪≫
      ((CondensedRing.upperStar Λ r).mapDerivedCategorySingleFunctor 0).app _).symm

end Langlands.Henniart.Laumon
