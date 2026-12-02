import Langlands.GroupScheme.IntegralModel.CongruenceLieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Reduction and coefficient conjugation on integral Lie modules -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison

private theorem eqBaseChangeIso_fst {S T : Scheme.{u}} (H : GroupScheme S)
    {a b : T ⟶ S} (h : a = b) :
    (eqToIso (congrArg (fun c => (GroupScheme.baseChange c).obj H) h)).hom.hom.hom.left ≫
      pullback.fst H.X.hom b = pullback.fst H.X.hom a := by
  subst b
  simp

private theorem kernelBaseChangeLinearEquiv_left (B C D : Type u)
    [CommRing B] [CommRing C] [CommRing D] [Algebra B C] [Algebra C D] [Algebra B D]
    [IsScalarTower B C D] (H : GroupScheme (Spec (CommRingCat.of B))) [IsAffineHom H.X.hom]
    (X : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap B C)).obj H) D)) :
    (Lie.kernelBaseChangeLinearEquiv B C H D X).toMul.val.left =
      X.toMul.val.left ≫ pullback.fst H.X.hom (algebraBaseMap B C) :=
  Lie.affineBaseChangeEquiv_left B C H (DualNumber D) X.toMul.val

private theorem targetMapLinear_left {B D : Type u} [CommRing B] [CommRing D] [Algebra B D]
    {H J : GroupScheme (Spec (CommRingCat.of B))} [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    (f : H ⟶ J) (X : Additive (lieKernel H D)) :
    (Lie.targetMapLinear f D X).toMul.val.left = X.toMul.val.left ≫ f.hom.hom.left := rfl

private abbrev dualResidueMap (A : Type u) [CommRing A] [IsLocalRing A] :=
  GeneralLinear.DualNumber.coefficientAlgMap
    (Algebra.ofId (CommRingCat.of A) (IsLocalRing.ResidueField A))

section SingleReduction

variable {B K : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [Field K]
    [Algebra B K] [IsFractionRing B K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (M : IntegralModel B K G)

local notation "k" => IsLocalRing.ResidueField B

local instance : IsAffineHom
    ((GroupScheme.baseChange (algebraBaseMap B k)).obj M.group).X.hom := by
  change IsAffineHom (pullback.snd M.group.X.hom (algebraBaseMap B k))
  infer_instance

private theorem lieReduction_fst (X : M.LieModule) :
    (GenericLie.equiv B M.specialFibre (M.lieReduction X)).toMul.val.left ≫
        pullback.fst M.group.X.hom (residueBaseMap B) =
      Spec.map (CommRingCat.ofHom (dualResidueMap B).toRingHom) ≫ X.toMul.val.left := by
  let e := Lie.kernelBaseChangeLinearEquiv B k M.group k
  let Y := lieKernelMapLinear M.group (Algebra.ofId (CommRingCat.of B) k) X
  let Z := e.symm Y
  let j := M.specialFibreAlgebraBaseIso.hom
  let p := pullback.fst M.group.X.hom (residueBaseMap B)
  let q := pullback.fst M.group.X.hom (algebraBaseMap B k)
  have hj : j.hom.hom.left ≫ p = q := eqBaseChangeIso_fst M.group algebraBaseMap_residueField
  have hY : Y.toMul.val.left =
      Spec.map (CommRingCat.ofHom (dualResidueMap B).toRingHom) ≫ X.toMul.val.left := rfl
  have hred : GenericLie.equiv B M.specialFibre (M.lieReduction X) =
      Lie.targetMapLinear j k Z := by
    rw [lieReduction_apply, residueLieEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have hZ := kernelBaseChangeLinearEquiv_left B k k M.group Z
  change (e Z).toMul.val.left = Z.toMul.val.left ≫ q at hZ
  have h : e Z = Y := e.apply_symm_apply Y
  rw [h] at hZ
  calc
    _ = (Lie.targetMapLinear j k Z).toMul.val.left ≫ p :=
      congrArg (fun V => V.toMul.val.left ≫ p) hred
    _ = (Z.toMul.val.left ≫ j.hom.hom.left) ≫ p :=
      congrArg (· ≫ p) (targetMapLinear_left j Z)
    _ = Z.toMul.val.left ≫ q := (Category.assoc _ _ _).trans (congrArg (Z.toMul.val.left ≫ ·) hj)
    _ = _ := hZ.symm.trans hY

end SingleReduction

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    [IsLocalHom (algebraMap R A)]

local notation "k" => IsLocalRing.ResidueField R
local notation "κ" => IsLocalRing.ResidueField A
local notation "M_A" => M.baseChange A L
local notation "Sκ" => baseChanged k κ M.specialFibre

omit [IsLocalRing R] in
/-- The scalar extension of an affine generic fibre is affine. -/
theorem residueLie_genericFibre_isAffineHom : IsAffineHom (baseChanged K L G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap K L))
  infer_instance

omit [IsAffineHom G.X.hom] [IsDomain A] in
/-- The residue-field extension of the special fibre of an integral model is affine. -/
theorem residueLie_specialFibre_isAffineHom : IsAffineHom (Sκ).X.hom := by
  change IsAffineHom (pullback.snd M.specialFibre.X.hom (baseMap k κ))
  infer_instance

attribute [local instance] residueLie_genericFibre_isAffineHom residueLie_specialFibre_isAffineHom

/-- The reduction of an integral tangent, transported to the residue-field
extension of the original special fibre. -/
def residueBaseChangeLie (X : (M_A).LieModule) : Additive (lieKernel Sκ κ) :=
  Lie.targetMapLinear (M.specialFibreBaseChangeIso A L).inv κ
    (GenericLie.equiv A (M_A).specialFibre ((M_A).lieReduction X))

section GaloisProjection

local instance baseChanged_affine {B C : Type u} [Field B] [Field C] [Algebra B C]
    {H : GroupScheme (Spec (CommRingCat.of B))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged B C H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (algebraBaseMap B C))
  infer_instance

private theorem baseChangeGaloisEquiv_fst {B C : Type u} [Field B] [Field C] [Algebra B C]
    (H : GroupScheme (Spec (CommRingCat.of B))) [IsAffineHom H.X.hom]
    (β : C ≃ₐ[B] C) (X : Additive (lieKernel (baseChanged B C H) C)) :
    (Lie.baseChangeGaloisEquiv B C H β X).toMul.val.left ≫
        pullback.fst H.X.hom (algebraBaseMap B C) =
      Spec.map (CommRingCat.ofHom
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of B) β.toAlgHom).toRingHom) ≫
        X.toMul.val.left ≫ pullback.fst H.X.hom (algebraBaseMap B C) := by
  let e := Lie.kernelBaseChangeLinearEquiv B C H C
  let Y := Lie.baseChangeGaloisEquiv B C H β X
  have h : e Y = lieKernelMapLinear H β.toAlgHom (e X) := by
    dsimp only [Y]
    rw [Lie.baseChangeGaloisEquiv_apply]
    exact e.apply_symm_apply _
  have hp := congrArg (fun V : Additive (lieKernel H C) => V.toMul.val.left) h
  rw [kernelBaseChangeLinearEquiv_left] at hp
  change _ = Spec.map (CommRingCat.ofHom
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of B) β.toAlgHom).toRingHom) ≫
      (e X).toMul.val.left at hp
  rwa [kernelBaseChangeLinearEquiv_left] at hp

end GaloisProjection

private theorem transport_through_coefficient_square
    {U V W X Y Z : Scheme.{u}} (t : U ⟶ V) (i : V ⟶ W) (p : W ⟶ Y) (q : Y ⟶ Z)
    (a : V ⟶ X) (b : X ⟶ Z) (ρ : U ⟶ X)
    (hi : i ≫ p ≫ q = a ≫ b) (ht : t ≫ a = ρ) :
    (t ≫ i) ≫ p ≫ q = ρ ≫ b := by
  rw [Category.assoc, hi, ← Category.assoc, ht]

private theorem residueBaseChangeLie_fst_fst (X : (M_A).LieModule) :
    (M.residueBaseChangeLie A L X).toMul.val.left ≫
      pullback.fst M.specialFibre.X.hom (baseMap k κ) ≫
      pullback.fst M.group.X.hom (residueBaseMap R) =
      (Spec.map (CommRingCat.ofHom (dualResidueMap A).toRingHom) ≫ X.toMul.val.left) ≫
        pullback.fst M.group.X.hom (Spec.algebraMap R A) := by
  let e := M.specialFibreBaseChangeIso A L
  let a := pullback.fst (M_A).group.X.hom (residueBaseMap A)
  let b := pullback.fst M.group.X.hom (Spec.algebraMap R A)
  let c := pullback.fst M.specialFibre.X.hom (baseMap k κ)
  let d := pullback.fst M.group.X.hom (residueBaseMap R)
  have hi : e.inv.hom.hom.left ≫ e.hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) e.inv_hom_id
  have hproj : e.hom.hom.hom.left ≫ a ≫ b = c ≫ d :=
    M.specialFibreBaseChangeIso_fst_fst A L
  have hp : e.inv.hom.hom.left ≫ c ≫ d = a ≫ b := by
    rw [← hproj, ← Category.assoc, hi, Category.id_comp]
  let Y := GenericLie.equiv A (M_A).specialFibre ((M_A).lieReduction X)
  have ht : Y.toMul.val.left ≫ a =
      Spec.map (CommRingCat.ofHom (dualResidueMap A).toRingHom) ≫ X.toMul.val.left :=
    lieReduction_fst (M_A) X
  change (Y.toMul.val.left ≫ e.inv.hom.hom.left) ≫ c ≫ d = _
  exact transport_through_coefficient_square _ _ _ _ _ _ _ hp ht

omit [IsDomain R] [IsDomain A] in
private theorem dualResidueMap_aut_square (α : A ≃ₐ[R] A) :
    Spec.map (CommRingCat.ofHom (dualResidueMap A).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) α.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of k) (IsLocalRing.ResidueField.mapAlgEquiv' α).toAlgHom).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (dualResidueMap A).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · exact (IsLocalRing.ResidueField.mapAlgEquiv'_residue α x.fst).symm
  · exact (IsLocalRing.ResidueField.mapAlgEquiv'_residue α x.snd).symm

private theorem hom_ext_two_pullbacks {S T U V W : Scheme.{u}}
    (d : T ⟶ S) (c : U ⟶ T) (p : V ⟶ S)
    (f g : W ⟶ pullback (pullback.snd p d) c)
    (h₁ : f ≫ pullback.fst (pullback.snd p d) c ≫ pullback.fst p d =
      g ≫ pullback.fst (pullback.snd p d) c ≫ pullback.fst p d)
    (h₂ : f ≫ pullback.snd (pullback.snd p d) c = g ≫ pullback.snd (pullback.snd p d) c) :
    f = g := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using h₁
    · simpa only [Category.assoc, pullback.condition] using congrArg (· ≫ c) h₂
  · exact h₂

private def residueLieProjection (Y : Additive (lieKernel Sκ κ)) :
    Spec (CommRingCat.of (DualNumber κ)) ⟶ M.group.X.left :=
  Y.toMul.val.left ≫ pullback.fst M.specialFibre.X.hom (baseMap k κ) ≫
    pullback.fst M.group.X.hom (residueBaseMap R)

omit [IsAffineHom G.X.hom] [IsDomain A] in
private theorem residueLieProjection_injective : Function.Injective (residueLieProjection M A) := by
  intro Y Z h
  have hbase : Y.toMul.val.left ≫ (Sκ).X.hom = Z.toMul.val.left ≫ (Sκ).X.hom :=
    (Over.w Y.toMul.val).trans (Over.w Z.toMul.val).symm
  have hleft : Y.toMul.val.left = Z.toMul.val.left :=
    hom_ext_two_pullbacks (residueBaseMap R) (baseMap k κ) M.group.X.hom
      Y.toMul.val.left Z.toMul.val.left h hbase
  exact Additive.toMul.injective (Subtype.ext (Over.OverMorphism.ext hleft))

private def extendedTangentProjection (X : (M_A).LieModule) :
    Spec (CommRingCat.of (DualNumber A)) ⟶ M.group.X.left :=
  X.toMul.val.left ≫ pullback.fst M.group.X.hom (Spec.algebraMap R A)

private def dualReduction (A : Type u) [CommRing A] [IsLocalRing A] :
    Spec (CommRingCat.of (DualNumber (IsLocalRing.ResidueField A))) ⟶
      Spec (CommRingCat.of (DualNumber A)) :=
  Spec.map (CommRingCat.ofHom (dualResidueMap A).toRingHom)

private def dualAutomorphism {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    (β : C ≃ₐ[B] C) : Spec (CommRingCat.of (DualNumber C)) ⟶
      Spec (CommRingCat.of (DualNumber C)) :=
  Spec.map (CommRingCat.ofHom
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of B) β.toAlgHom).toRingHom)

private theorem residueLieProjection_reduction (X : (M_A).LieModule) :
    residueLieProjection M A (M.residueBaseChangeLie A L X) =
      dualReduction A ≫ extendedTangentProjection M A L X := by
  let x := X.toMul.val.left
  let ρ := dualReduction A
  let j := pullback.fst M.group.X.hom (Spec.algebraMap R A)
  have h : residueLieProjection M A (M.residueBaseChangeLie A L X) = (ρ ≫ x) ≫ j :=
    residueBaseChangeLie_fst_fst M A L X
  exact h.trans (Category.assoc ρ x j)

omit [IsAffineHom G.X.hom] [IsDomain A] in
private theorem residueLieProjection_galois (β : κ ≃ₐ[k] κ) (Y : Additive (lieKernel Sκ κ)) :
    residueLieProjection M A (Lie.baseChangeGaloisEquiv k κ M.specialFibre β Y) =
      dualAutomorphism β ≫ residueLieProjection M A Y := by
  let p := pullback.fst M.specialFibre.X.hom (baseMap k κ)
  let q := pullback.fst M.group.X.hom (residueBaseMap R)
  let Z := Lie.baseChangeGaloisEquiv k κ M.specialFibre β Y
  have h : Z.toMul.val.left ≫ p = dualAutomorphism β ≫ Y.toMul.val.left ≫ p :=
    baseChangeGaloisEquiv_fst M.specialFibre β Y
  change Z.toMul.val.left ≫ p ≫ q = dualAutomorphism β ≫ Y.toMul.val.left ≫ p ≫ q
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h).trans
    ((Category.assoc _ _ _).trans (congrArg (dualAutomorphism β ≫ ·) (Category.assoc _ _ _))))

omit [IsLocalRing R] [IsAffineHom G.X.hom] [IsLocalRing A] [IsLocalHom (algebraMap R A)] in
private theorem extendedTangentProjection_conjugate (α : A ≃ₐ[R] A) (X : (M_A).LieModule) :
    extendedTangentProjection M A L (M.coefficientConjugateLie A L α X) =
      dualAutomorphism α ≫ extendedTangentProjection M A L X :=
  coefficientConjugateLie_fst M A L α X

attribute [local irreducible] residueLieProjection extendedTangentProjection

private theorem commuting_reduction_of_projections {D E B : Scheme.{u}} {I J : Type u}
    (red : I → J) (α : I → I) (β : J → J)
    (p : I → (E ⟶ B)) (q : J → (D ⟶ B))
    (ρ : D ⟶ E) (a : E ⟶ E) (b : D ⟶ D) (x : I)
    (hq : Function.Injective q) (hα : p (α x) = a ≫ p x)
    (hred : ∀ y, q (red y) = ρ ≫ p y) (hβ : q (β (red x)) = b ≫ q (red x))
    (hρ : ρ ≫ a = b ≫ ρ) : red (α x) = β (red x) := by
  apply hq
  rw [hred, hα, hβ, hred, ← Category.assoc, hρ, Category.assoc]

/-- Reduction of an integral Lie vector to the residue extension intertwines
coefficient conjugation with the action on the special fibre of the original model. -/
theorem residueBaseChangeLie_coefficientConjugateLie (α : A ≃ₐ[R] A) (X : (M_A).LieModule) :
    M.residueBaseChangeLie A L (M.coefficientConjugateLie A L α X) =
      Lie.baseChangeGaloisEquiv k κ M.specialFibre (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (M.residueBaseChangeLie A L X) := by
  let β := IsLocalRing.ResidueField.mapAlgEquiv' α
  let I := (M_A).LieModule
  let J := Additive (lieKernel Sκ κ)
  let f : I → J := M.residueBaseChangeLie A L
  let g : I → I := M.coefficientConjugateLie A L α
  let h : J → J := Lie.baseChangeGaloisEquiv k κ M.specialFibre β
  let p := extendedTangentProjection M A L
  let q := residueLieProjection M A
  let ρ := dualReduction A
  let a := dualAutomorphism α
  let b := dualAutomorphism β
  have hp : p (g X) = a ≫ p X := extendedTangentProjection_conjugate M A L α X
  have hf (Y : I) : q (f Y) = ρ ≫ p Y := residueLieProjection_reduction M A L Y
  have hh : q (h (f X)) = b ≫ q (f X) := residueLieProjection_galois M A β (f X)
  have hρ : ρ ≫ a = b ≫ ρ := dualResidueMap_aut_square A α
  have result := commuting_reduction_of_projections f g h p q ρ a b X
    (residueLieProjection_injective M A) hp hf hh hρ
  exact result

end Langlands.GroupScheme.IntegralModel
