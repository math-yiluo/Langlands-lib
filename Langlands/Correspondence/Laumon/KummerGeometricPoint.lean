import Langlands.Correspondence.Laumon.ArithmeticKummerPoint

/-!
# The Kummer line at a separably closed point

A point of the multiplicative group over a separably closed field lifts to the Kummer
cover, by choosing a root of its invertible coordinate. The Kummer line becomes the
regular coefficient module at that point.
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

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  {n : ℕ} [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [NeZero n] in
private theorem exists_section_root {Y : Scheme.{u}} (s : Spec (.of Ω) ⟶ Y)
    (a : Γ(Y, ⊤)) (hn : IsUnit (n : Γ(Y, ⊤))) :
    ∃ b : Γ(Spec (.of Ω), ⊤), b ^ n = s.appTop a := by
  let E := Scheme.ΓSpecIso (.of Ω)
  let : NeZero (n : Ω) := ⟨by
    have h := (hn.map s.appTop.hom).map E.hom.hom
    simpa only [map_natCast, isUnit_iff_ne_zero] using h⟩
  obtain ⟨b, hb⟩ := IsSepClosed.exists_pow_nat_eq (E.hom (s.appTop a)) n
  refine ⟨E.inv b, ?_⟩
  rw [← map_pow, hb]
  exact CommRingCat.inv_hom_apply E (s.appTop a)

local notation "Y" => Over.left (fourierPuncturedLine k)
local notation "Q" => kummerCoverOver Y n (puncturedCoordinate k)
local notation "K" => condensedKummerLine (f := puncturedCoordinate k)
  (puncturedRootOfUnity_pow k n hζ₀) ℓ χ

private def kummerLineChangeIso (s : Spec (.of Ω) ⟶ Y)
    (t : Spec (.of Ω) ⟶ (Q).left) (ht : t ≫ (Q).hom = s) :
    (CondensedRing.upperStar Λ s).obj (kummerLine k ℓ n hζ₀ χ) ≅
      (CondensedRing.upperStar Λ (t ≫ (Q).hom)).obj K :=
  (CondensedRing.upperStar Λ s).mapIso
      (eqToIso (kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ)) ≪≫
    eqToIso (congrArg (fun f ↦ (CondensedRing.upperStar Λ f).obj K) ht.symm)

set_option maxHeartbeats 4000000 in
private def kummerLineTrivialization (s : Spec (.of Ω) ⟶ Y) (t : Spec (.of Ω) ⟶ (Q).left) :
    (CondensedRing.upperStar Λ (t ≫ (Q).hom)).obj K ≅
      Mod.regular (condensedRingObj Λ (Spec (.of Ω))) :=
  condensedKummerLinePullbackIso (f := puncturedCoordinate k)
    (puncturedRootOfUnity_pow k n hζ₀) ℓ
    (kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀)
    (show IsUnit (puncturedCoordinate k) from gmCoordinate_isUnit k)
    s (kummerConstantRoot_isPrimitiveRoot (fourierPuncturedLine k) s hζ₀) χ t

/-- The pullback of the Kummer line to a separably closed point is the regular module. -/
def kummerLineGeometricPointIso (s : Spec (.of Ω) ⟶ Y) :
    (CondensedRing.upperStar Λ s).obj (kummerLine k ℓ n hζ₀ χ) ≅
      Mod.regular (condensedRingObj Λ (Spec (.of Ω))) :=
  let hb := (exists_section_root s (puncturedCoordinate k)
    (kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀)).choose_spec
  let t := Scheme.kummerCoverLift s _ hb
  kummerLineChangeIso ℓ hζ₀ χ s t (Scheme.kummerCoverLift_comp_π _ _ _) ≪≫
    kummerLineTrivialization ℓ hζ₀ χ s t

/-- The derived pullback of the degree-zero Kummer line to a separably closed point is the
monoidal unit. -/
def derivedKummerLineGeometricPointIso (s : Spec (.of Ω) ⟶ (fourierPuncturedLine k).left) :
    L((s)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅ 𝟙_ _ :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ s).app _ ≪≫
    ((CondensedRing.upperStar Λ s).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (kummerLineGeometricPointIso ℓ hζ₀ χ s) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

end Langlands.Henniart.Laumon
