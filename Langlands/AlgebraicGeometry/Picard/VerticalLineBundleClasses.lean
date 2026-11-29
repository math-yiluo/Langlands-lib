import Langlands.AlgebraicGeometry.Picard.VerticalLineBundle
import Langlands.AlgebraicGeometry.Picard.GenericLineBundlePrincipalOpen
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoClassGroup

/-! # Vertical comparison in groups of line-bundle classes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.VerticalLineBundle

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

/-- A local affine scheme has trivial line-bundle class group. -/
theorem isoClass_eq_one_on_localSpec {R : Type u} [CommRing R] [IsLocalRing R]
    (c : Pic (Spec (CommRingCat.of R))) : c = 1 := by
  induction c using LineBundle.IsoClasses.ind with
  | h L =>
    let S := Spec (CommRingCat.of R)
    let x := IsLocalRing.closedPoint R
    obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
    have hU : U = ⊤ := top_le_iff.mp fun y _ ↦
      (IsLocalRing.specializes_closedPoint y).mem_open U.isOpen hx
    rw [← LineBundle.isoClass_trivial]
    exact LineBundle.isoClass_eq_iff.mpr (LineBundle.nonempty_iso_trivial_of_restrict_top L U hU e)

/-- If the class vanishes after the fraction-field base change, it is pulled back
from the section. The morphism to the affine coefficient ring need only send the
generic point of the base of `q` to the generic point of that spectrum. -/
theorem eq_pullback_section_of_fractionField
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (q : Y ⟶ X) [Flat q] [GeometricallyIntegral q] [UniversallyOpen q]
    (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (p : X ⟶ Spec (CommRingCat.of R))
    (hp : p (genericPoint X) = genericPoint (Spec (CommRingCat.of R)))
    [QuasiCompact (q ≫ p)] [QuasiSeparated (q ≫ p)]
    (c : Pic Y) (hc : pull (pullback.fst (q ≫ p) (Spec.algebraMap R K)) c = 1) :
    c = pull (q ≫ s) c := by
  induction c using LineBundle.IsoClasses.ind with
  | h L =>
    rw [LineBundle.pullbackHom_isoClass, ← LineBundle.isoClass_trivial] at hc
    obtain ⟨e⟩ := LineBundle.isoClass_eq_iff.mp hc
    obtain ⟨f, hf, htriv⟩ :=
      exists_principalOpen_trivial_of_fractionField_trivial (K := K) (q ≫ p) L
        ⟨(LineBundle.forget _).mapIso e⟩
    obtain ⟨i⟩ := nonempty_iso_pullback_section q s hs hX hY L f (fun y hy ↦
      hf y ((congrArg p hy).trans hp)) htriv
    exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ i)

/-- Suppose a class agrees generically with the pullback of a class from a
parameter scheme. Evaluations at two sections of `q` agree if their parameter
values both factor through the local coefficient scheme. -/
theorem equal_section_classes_of_fractionField_parameterClass
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y V : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (q : Y ⟶ X) [Flat q] [GeometricallyIntegral q] [UniversallyOpen q]
    (s a : X ⟶ Y) (hs : s ≫ q = 𝟙 X) (ha : a ≫ q = 𝟙 X)
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (p : X ⟶ Spec (CommRingCat.of R))
    (hp : p (genericPoint X) = genericPoint (Spec (CommRingCat.of R)))
    [QuasiCompact (q ≫ p)] [QuasiSeparated (q ≫ p)]
    (r : Y ⟶ V) (b d : Spec (CommRingCat.of R) ⟶ V)
    (hb : a ≫ r = p ≫ b) (hd : s ≫ r = p ≫ d)
    (c : Pic Y) (m : Pic V)
    (hc : let j := pullback.fst (q ≫ p) (Spec.algebraMap R K)
      pull j c = pull j (pull r m)) :
    pull a c = pull s c := by
  let n := c / pull r m
  have hn : pull (pullback.fst (q ≫ p) (Spec.algebraMap R K)) n = 1 := by
    change pull (pullback.fst (q ≫ p) (Spec.algebraMap R K)) (c / pull r m) = 1
    change pull (pullback.fst (q ≫ p) (Spec.algebraMap R K)) c =
      pull (pullback.fst (q ≫ p) (Spec.algebraMap R K)) (pull r m) at hc
    rw [map_div, hc]
    exact div_self' _
  have hcomp := eq_pullback_section_of_fractionField q s hs hX hY p hp n hn
  have he : pull a n = pull s n := by
    calc
      pull a n = pull a (pull (q ≫ s) n) := congrArg (pull a) hcomp
      _ = pull s n := by
        rw [LineBundle.pullbackHom_comp, ← Category.assoc, ha, Category.id_comp]
  have hparam (f : X ⟶ Y) (e : Spec (CommRingCat.of R) ⟶ V) (h : f ≫ r = p ≫ e) :
      pull f (pull r m) = 1 := by
    rw [LineBundle.pullbackHom_comp, h, ← LineBundle.pullbackHom_comp,
      isoClass_eq_one_on_localSpec (pull e m), map_one]
  simpa only [n, map_div, hparam a b hb, hparam s d hd, div_one] using he

end Langlands.AlgebraicGeometry.Picard.VerticalLineBundle
