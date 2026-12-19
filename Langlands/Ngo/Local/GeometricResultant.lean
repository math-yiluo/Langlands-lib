import Langlands.Ngo.Local.FramedDiscTransfer
import Langlands.Ngo.Local.DiscFrame

/-! # The resultant on a geometric disc in a common frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
universe u v w z t
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

section Extension
variable {k K : Type u} [Field k] [Field K] (L : Type u) [Field L] [Algebra K L]
    {S : Scheme.{u}} {Y : Over S} (x : Spec (CommRingCat.of (PowerSeries K)) ⟶ Y.left)

/-- Extension of the disc coefficients. -/
abbrev discCoefficientExtensionMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Spec (CommRingCat.of (PowerSeries L)) ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L)))

/-- The parameter on the extended disc regarded as a morphism over its base. -/
def extendParameter : Over.mk (discCoefficientExtensionMap K L ≫ x ≫ Y.hom) ⟶ Y :=
  Over.homMk (discCoefficientExtensionMap K L ≫ x) (Category.assoc _ _ _)

theorem discCoefficientExtensionMap_over [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    {r : Spec (CommRingCat.of (PowerSeries K)) ⟶ S} {f : S ⟶ Spec (CommRingCat.of k)}
    (hr : r ≫ f = Spec.algebraMap k (PowerSeries K)) :
    (discCoefficientExtensionMap K L ≫ r) ≫ f = Spec.algebraMap k (PowerSeries L) := by
  rw [Category.assoc, hr]
  unfold discCoefficientExtensionMap Spec.algebraMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change PowerSeries.map (algebraMap K L) (algebraMap k (PowerSeries K) z) =
    algebraMap k (PowerSeries L) z
  rw [PowerSeries.algebraMap_apply, PowerSeries.map_C, PowerSeries.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

theorem generic_extension {Z : Scheme.{u}} (y : Spec (CommRingCat.of (PowerSeries K)) ⟶ Z)
    {V : Z.Opens} (hy : (Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ y) ⁻¹ᵁ V = ⊤) :
    (Spec.algebraMap (PowerSeries L) (LaurentSeries L) ≫ discCoefficientExtensionMap K L ≫ y) ⁻¹ᵁ V = ⊤ := by
  let i : CommAlgCat.of K K ⟶ CommAlgCat.of K L := CommAlgCat.ofHom (Algebra.ofId K L)
  let j : Spec (CommRingCat.of (LaurentSeries L)) ⟶ Spec (CommRingCat.of (LaurentSeries K)) :=
    Spec.map (CommRingCat.ofHom (laurentMap (k := CommRingCat.of K) i))
  have he : Spec.algebraMap (PowerSeries L) (LaurentSeries L) ≫ discCoefficientExtensionMap K L =
      j ≫ Spec.algebraMap (PowerSeries K) (LaurentSeries K) := by
    unfold j discCoefficientExtensionMap Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact (laurentMap_coe (k := CommRingCat.of K) i t).symm
  rw [← Category.assoc, he, Category.assoc, Scheme.Hom.comp_preimage, hy]
  rfl

end Extension

open Cameral Cameral.FixedChart Cameral.AffineChart


variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ η ν}
  {L : Type u} [Field L] [Algebra k L] {r : Spec (CommRingCat.of (PowerSeries L)) ⟶ S}
  (s : Q.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ B.base.bundle)
  (hr : r ≫ f = Spec.algebraMap k (PowerSeries L))

local notation "dH" => discParam (η.map.app _ s) c hr
local notation "dG" => discParam (δ.map.app _ s) (c ≫ ν) hr

/-- Taking the coordinate map of a parameter commutes with transfer of the parameter. -/
theorem discParam_transfer (l : IsFramedTransfer h A B δ η ν) :
    dG = (dH).comp (Subalgebra.inclusion (invariants_le k h)) := by
  have hw := (discParam_spec (δ.map.app _ s) (c ≫ ν) hr).symm.trans
    (ambient_spec s c (dH).toRingHom (discParam_spec (η.map.app _ s) c hr) l)
  have he := Spec.map_injective hw
  exact AlgHom.ext fun z => congrArg (fun g => g.hom z) he

theorem transferArc_regular (l : IsFramedTransfer h A B δ η ν)
    (ha : (Spec.algebraMap (PowerSeries L) (LaurentSeries L) ≫ (c ≫ ν).left) ⁻¹ᵁ A.regular = ⊤) :
    transferArc (invariants_le L h) (extendArc dH) (rootDiscriminant L G) ≠ 0 := by
  rw [← extendArc_transfer h dH, ← discParam_transfer s c hr l,
    ← invariantScalarMap_discriminant k L G, extendArc_apply]
  exact discParam_regular _ _ _ ha

variable [Module.Free ℤ X] [Module.Finite ℤ X] [G.IsReduced] [Finite G.weylGroup] {T : Finset X} (hs : IsComplementaryHalf G H T)

theorem invariantScalarMap_resultant :
    invariantScalarMap k L H (endoscopicResultant h (invariants_le k h) hs) =
      endoscopicResultant h (invariants_le L h) hs := by
  apply Subtype.ext
  change toralScalarMap k L X (endoscopicResultant h (invariants_le k h) hs).val = _
  rw [endoscopicResultant_val, endoscopicResultant_val]
  simp [toralResultantProduct]

/-- Equation of the pullback of the resultant divisor in the chosen frame. -/
def discResultant (h : IsRootSubdatum G H) (η : Q.ChangeOfGroup σ φ)
    (hs : IsComplementaryHalf G H T) : PowerSeries L :=
  discParam (η.map.app _ s) c hr (endoscopicResultant h (invariants_le k h) hs)

theorem extendArc_resultant :
    extendArc dH (endoscopicResultant h (invariants_le L h) hs) = discResultant s c hr h η hs := by
  rw [← invariantScalarMap_resultant (k := k) (L := L) (h := h) hs, extendArc_apply]
  rfl

end Langlands.Ngo.Local
