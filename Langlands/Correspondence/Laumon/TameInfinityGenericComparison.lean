import Langlands.Correspondence.Laumon.KummerGeometricPoint
import Langlands.Correspondence.Laumon.LocalTameFourier

/-!
# Comparison of the generic and trait nearby-cycle models on the tame infinity chart

The two models use the same geometric generic fibre, generic inclusion and special inclusion.
Comparing the pullbacks of their inputs to the geometric generic fibre therefore suffices to
compare their nearby cycles. At this stage the generic product's target Kummer twist is trivial.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "p" => tameInfinityProjection k
local notation "ι" => endStrictRingHom k
local notation "G" => tameInfinityGenericNearbyModel k
local notation "M" => traitNearbyModel ι p
local notation "jη" => puncturedEndToTrait k FourierEnd.dualInfinity
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "Ω" => endGenericClosure k
local notation "π" => strictChartProjection ι p
local notation "prEta" => tameInfinityGenericChart k ↘ η

/-- The arithmetic generic chart's inclusion in the chart over the trait. -/
abbrev tameInfinityGenericToChart : tameInfinityGenericChart k ⟶ tameInfinityChart k :=
  AffineSpace.map PUnit jη

/-- Projection from the chart over the trait to the affine line over the constant field. -/
abbrev tameInfinityChartToLine : tameInfinityChart k ⟶ affineLine k :=
  AffineSpace.map PUnit (Spec.map (CommRingCat.ofHom (endConstantHom k)))

private abbrev prY : tameInfinityGenericChart k ⟶ affineLine k :=
  AffineSpace.map PUnit (Spec.map (CommRingCat.ofHom ((endRing k).subtype.comp (endConstantHom k))))

private abbrev geometricGenericProjection : (G).generic ⟶ Spec (.of Ω) :=
  pullback.snd (strictChartGenericPoint ι p)
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) Ω)))

private abbrev geometricGenericToEta : Spec (.of Ω) ⟶ η :=
  Spec.map (CommRingCat.ofHom (algebraMap (endField k) Ω))

/-- The maps from the geometric generic fibre to the arithmetic chart agree. -/
theorem tameInfinityGenericToChart_comp :
    (G).ε ≫ tameInfinityGenericToChart k = (M).ε ≫ π :=
  IsPullback.lift_fst (tameInfinityGenericChart_isPullback k) _ _ _

private theorem geometricGenericProjection_comp :
    geometricGenericProjection k ≫ geometricGenericToEta k = (G).ε ≫ prEta :=
  (IsPullback.lift_snd (tameInfinityGenericChart_isPullback k) _ _ _).symm

private theorem genericToChart_comp_toLine :
    tameInfinityGenericToChart k ≫ tameInfinityChartToLine k = prY k := by
  rw [← AffineSpace.map_comp, puncturedEndToTrait, ← Spec.map_comp]
  rfl

section Coefficients

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" X "]" => DerivedCategory
  (Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- An isomorphism between the two geometric generic pullbacks induces an isomorphism of
nearby cycles, because the two models have the same generic and special inclusions. -/
def tameInfinityGenericNearbyCyclesIsoOfGeometricIso
    {A : D[tameInfinityGenericChart k]} {B : D[tameInfinityChart k]}
    (e : L(((G).ε)^*⟦Λ⟧).obj A ≅ L(((M).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι p B)) :
    ((G).nearbyCycles Λ).obj A ≅ chartNearbyCycles Λ ι p B :=
  (R(((M).j)_*⟦Λ⟧) ⋙ L(((M).i)^*⟦Λ⟧)).mapIso e

/-- The generic and trait models give the same nearby cycles on a complex pulled back from the
chart over the trait. -/
def tameInfinityGenericNearbyCyclesIso (B : D[tameInfinityChart k]) :
    ((G).nearbyCycles Λ).obj (L((tameInfinityGenericToChart k)^*⟦Λ⟧).obj B) ≅
      chartNearbyCycles Λ ι p B :=
  tameInfinityGenericNearbyCyclesIsoOfGeometricIso k ℓ
    (((leftDerivedUpperStarCompOfEq Λ (tameInfinityGenericToChart_comp k)).app B).symm ≪≫
      (leftDerivedUpperStarComp Λ (M).ε π).app B)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (n : ℕ) [NeZero n] {ζ₀ : k}
  (hζ₀ : IsPrimitiveRoot ζ₀ n) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "K" => CategoryTheory.Functor.obj (DerivedCategory.singleFunctor _ 0)
  (kummerLine k ℓ n hζ₀ χ)
local notation "B" => tameInfinityLineFactor k ℓ n hζ₀ χ ψ
local notation "q" => puncturedEndToGm k FourierEnd.dualInfinity

private def geometricGenericKummerIso :
    L(((G).ε)^*⟦Λ⟧).obj (L((prEta ≫ q)^*⟦Λ⟧).obj K) ≅ 𝟙_ _ := by
  let : IsSepClosed Ω := IsSepClosure.sep_closed (endField k)
  have h : geometricGenericProjection k ≫ (geometricGenericToEta k ≫ q) =
      (G).ε ≫ (prEta ≫ q) := by
    rw [← Category.assoc, geometricGenericProjection_comp, Category.assoc]
  exact ((leftDerivedUpperStarComp Λ (G).ε (prEta ≫ q)).app K).symm ≪≫
    (leftDerivedUpperStarCompOfEq Λ h).app K ≪≫
    L((geometricGenericProjection k)^*⟦Λ⟧).mapIso
      (derivedKummerLineGeometricPointIso ℓ hζ₀ χ (geometricGenericToEta k ≫ q)) ≪≫
    leftDerivedUpperStarUnitIso Λ (geometricGenericProjection k)

private def geometricGenericProductIso :
    L(((G).ε)^*⟦Λ⟧).obj (tameInfinityGenericProduct k ℓ n hζ₀ χ ψ) ≅
      L(((G).ε)^*⟦Λ⟧).obj (L((tameInfinityGenericToChart k)^*⟦Λ⟧).obj
        (L((tameInfinityChartToLine k)^*⟦Λ⟧).obj B)) := by
  let C := L((prY k)^*⟦Λ⟧).obj B
  let T := L((prEta ≫ q)^*⟦Λ⟧).obj K
  let F := L(((G).ε)^*⟦Λ⟧)
  exact ((leftDerivedUpperStarTensorIso Λ (G).ε).app C).app T ≪≫
    tensorIso (Iso.refl (F.obj C)) (geometricGenericKummerIso k ℓ n hζ₀ χ) ≪≫
    ρ_ (F.obj C) ≪≫
    F.mapIso ((leftDerivedUpperStarCompOfEq Λ (genericToChart_comp_toLine k)).app B)

/-- After passage to the geometric generic fibre, the target Kummer factor in the generic
product becomes the unit. Its nearby cycles are those of the constant family of the line
factor. -/
def tameInfinityGenericProductNearbyCyclesIso :
    ((G).nearbyCycles Λ).obj (tameInfinityGenericProduct k ℓ n hζ₀ χ ψ) ≅
      chartNearbyCycles Λ ι p (L((tameInfinityChartToLine k)^*⟦Λ⟧).obj B) :=
  (R(((M).j)_*⟦Λ⟧) ⋙ L(((M).i)^*⟦Λ⟧)).mapIso
      (geometricGenericProductIso k ℓ n hζ₀ χ ψ) ≪≫
    tameInfinityGenericNearbyCyclesIso k ℓ (L((tameInfinityChartToLine k)^*⟦Λ⟧).obj B)

end Coefficients

end Langlands.Henniart.Laumon
