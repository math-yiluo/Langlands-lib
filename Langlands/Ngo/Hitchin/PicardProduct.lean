import Langlands.Ngo.Hitchin.PicardComponents
import Langlands.GroupScheme.TorsorProductMaps
import Langlands.GroupScheme.TorsorProductPullback
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TrivialTorsor
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Contracted products on connected families of torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H : GroupScheme S} {P : FppfTorsor H}

variable [IsCommMonObj H.X]

/-- The same scheme with the left action composed with inversion. -/
def oppositeTorsor (P : FppfTorsor H) : FppfTorsor H where
  X := P.X
  action := P.inverseAction
  flat := P.flat
  lfp := P.lfp
  surjective := P.surjective
  isIso_leftSMul := by
    let _ := P.inverseAction
    refine ModObj.isIso_leftSMul_iff.mpr ?_
    intro Z x y
    obtain ⟨g, hg, hu⟩ := P.simplyTransitive x y
    refine ⟨g⁻¹, ?_, ?_⟩
    · exact (P.inverseAction_smul g⁻¹ x).trans (by rw [inv_inv]; exact hg)
    · intro h hh
      exact inv_eq_iff_eq_inv.mp (hu _ ((P.inverseAction_smul h x).symm.trans hh))

/-- The unique group point carrying the first representative to the second
trivializes the product with the opposite torsor. -/
def ContractedProduct.cancelHom [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (D : ContractedProduct P.oppositeTorsor P) : D.Q ⟶ trivial H := by
  refine (D.existsUnique_hom (trivial H) (fun p q => torsorDiff P.isIso_leftSMul p q)
    ?_ ?_ ?_).exists.choose
  · intro T U t p q
    change U ⟶ P.X at p
    change t ≫ torsorDiff P.isIso_leftSMul p q = torsorDiff P.isIso_leftSMul (t ≫ p) (t ≫ q)
    apply eq_torsorDiff
    rw [← ModObj.comp_smul, torsorDiff_smul]
  · intro T h p q
    change T ⟶ P.X at p
    change torsorDiff P.isIso_leftSMul (letI := P.inverseAction; h • p) q =
      h * torsorDiff P.isIso_leftSMul p q
    rw [inverseAction_smul, mul_comm]
    symm
    apply eq_torsorDiff
    rw [mul_smul, smul_inv_smul, torsorDiff_smul]
  · intro T h p q
    change T ⟶ P.X at p
    change torsorDiff P.isIso_leftSMul p (h • q) = h * torsorDiff P.isIso_leftSMul p q
    symm
    apply eq_torsorDiff
    rw [mul_smul, torsorDiff_smul]

end Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

open FppfTorsor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (H : CommGroupScheme X.left) {S : Over (Spec (CommRingCat.of k))}

/-- A contracted product of families restricts to a product in the fibre. -/
def picardFiberProduct (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S)
    {P R : Fiber H.toGrp (family X S)} (D : ContractedProduct P R) :
    ContractedProduct ((picardFiber X H s).obj P) ((picardFiber X H s).obj R) :=
  ((D.pullback (parameterFiber X s).left).changeGroup
    (groupComparison H.toGrp (parameterFiber X s))).changeGroup (baseChangeIdIso H.toGrp)

/-- The restriction of a constant family is canonically isomorphic to its value. -/
def constantPicardFiber (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S)
    (R : FppfTorsor H.toGrp) :
    (picardFiber X H s).obj (R.pullback (family X S).hom) ⟶ R :=
  ((R.pullbackComparison (family X S).hom (parameterFiber X s).left (𝟙 X.left)
    (Over.w (parameterFiber X s))).changeGroup (baseChangeIdIso H.toGrp)) ≫ R.pullbackId

theorem picardClass_hom {P R : FppfTorsor H.toGrp} (a : P ⟶ R) :
    picardClass X H P = picardClass X H R := picardClass_iso X H (asIso a)

variable [IsAffineHom H.X.hom]

/-- A choice of contracted product. Its component will be independent of the choice. -/
def picardProduct (P R : FppfTorsor H.toGrp) : ContractedProduct P R :=
  (ContractedProduct.nonempty twistedTorsorStatement P R).some

set_option backward.isDefEq.respectTransparency.types false in
private theorem familyProduct_nonempty (P R : Fiber H.toGrp (family X S)) :
    Nonempty (ContractedProduct P R) := by
  let G := (CommGroupScheme.baseChange (family X S).hom).obj H
  have : IsAffineHom G.X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom (family X S).hom)
    exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom H.X.hom›
  exact ContractedProduct.nonempty (H := G.toGrp) twistedTorsorStatement P R

private def repSum (P R : FppfTorsor H.toGrp) : picardComponents X H :=
  picardClass X H (picardProduct X H P R).Q

private theorem repSum_swap (P R : FppfTorsor H.toGrp) :
    repSum X H P R = repSum X H R P :=
  picardClass_iso X H (asIso ((picardProduct X H P R).braiding (picardProduct X H R P)))

private theorem repSum_fiber (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S)
    (P : Fiber H.toGrp (family X S)) (R : FppfTorsor H.toGrp)
    (D : ContractedProduct P (R.pullback (family X S).hom)) :
    picardClass X H ((picardFiber X H s).obj D.Q) = repSum X H ((picardFiber X H s).obj P) R :=
  picardClass_hom X H ((picardFiberProduct X H s D).map
    (picardProduct X H _ R) (𝟙 _) (constantPicardFiber X H s R))

private theorem repSum_step (P Q R : FppfTorsor H.toGrp) (h : PicardStep X H P Q) :
    repSum X H P R = repSum X H Q R := by
  cases h with
  | iso i =>
    exact picardClass_iso X H (asIso ((picardProduct X H _ R).map
      (picardProduct X H _ R) i.hom (𝟙 R)))
  | @family S _ s t A =>
    obtain ⟨D⟩ := familyProduct_nonempty X H A (R.pullback (family X S).hom)
    rw [← repSum_fiber X H s A R D, ← repSum_fiber X H t A R D]
    exact picardClass_family X H s t D.Q

instance : Add (picardComponents X H) where
  add := Quot.lift₂ (repSum X H) (by
    intro R P Q h
    rw [repSum_swap X H R P, repSum_swap X H R Q, repSum_step X H P Q R h])
    (repSum_step X H)

/-- Every representative of a contracted product computes the same sum. -/
theorem picardClass_product {P R : FppfTorsor H.toGrp} (D : ContractedProduct P R) :
    picardClass X H D.Q = picardClass X H P + picardClass X H R :=
  picardClass_iso X H (asIso (D.map (picardProduct X H P R) (𝟙 P) (𝟙 R)))

instance : AddCommSemigroup (picardComponents X H) where
  add_assoc a b c := by
    obtain ⟨P, rfl⟩ := picardClass_surjective X H a
    obtain ⟨R, rfl⟩ := picardClass_surjective X H b
    obtain ⟨L, rfl⟩ := picardClass_surjective X H c
    let D := picardProduct X H P R
    let E := picardProduct X H R L
    exact picardClass_iso X H (asIso (D.associator (picardProduct X H D.Q L)
      E (picardProduct X H P E.Q)))
  add_comm a b := by
    obtain ⟨P, rfl⟩ := picardClass_surjective X H a
    obtain ⟨R, rfl⟩ := picardClass_surjective X H b
    exact repSum_swap X H P R

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

instance : Zero (picardComponents X H) := ⟨picardClass X H (FppfTorsor.trivial H.toGrp)⟩

omit [IsAffineHom H.X.hom] in
@[simp] theorem picardClass_trivial :
    picardClass X H (FppfTorsor.trivial H.toGrp) = 0 := rfl

private theorem zero_add_class (a : picardComponents X H) : 0 + a = a := by
  obtain ⟨R, rfl⟩ := picardClass_surjective X H a
  let D := picardProduct X H (FppfTorsor.trivial H.toGrp) R
  exact (picardClass_iso X H (asIso (D.unitHom (1 : 𝟙_ (Over X.left) ⟶ H.X)))).symm

private theorem exists_neg_class (a : picardComponents X H) : ∃ b, b + a = 0 := by
  obtain ⟨P, rfl⟩ := picardClass_surjective X H a
  let D := picardProduct X H P.oppositeTorsor P
  exact ⟨picardClass X H P.oppositeTorsor, picardClass_iso X H (asIso D.cancelHom)⟩

instance : Neg (picardComponents X H) := ⟨fun a => (exists_neg_class X H a).choose⟩

/-- The additive group of components, with contracted product as addition. -/
instance picardComponentsGroup : AddCommGroup (picardComponents X H) where
  zero_add := zero_add_class X H
  add_zero a := (add_comm a 0).trans (zero_add_class X H a)
  neg_add_cancel a := (exists_neg_class X H a).choose_spec
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem picardClass_opposite (P : FppfTorsor H.toGrp) :
    picardClass X H P.oppositeTorsor = -picardClass X H P := by
  symm
  apply neg_eq_of_add_eq_zero_left
  let D := picardProduct X H P.oppositeTorsor P
  exact picardClass_iso X H (asIso D.cancelHom)

end Langlands.Ngo.Hitchin
