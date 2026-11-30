import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValueStatement

/-! # Character values of conjugate points in a tower of base changes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false

namespace Langlands.GroupScheme.GaloisPointComparison

section Untwist

variable (k M : Type u) [Field k] [Field M] [Algebra k M] (τ : M ≃ₐ[k] M)
  {A : Type u} [CommRing A] [Algebra M A] [Algebra k A] [IsScalarTower k M A]

omit [IsScalarTower k M A] in
/-- An endomorphism over the original field that undoes a coefficient
automorphism on scalars is an algebra map out of the twisted test algebra. -/
private def untwistAlgHom (θ : A →ₐ[k] A)
    (hθ : ∀ m, θ (algebraMap M A (τ m)) = algebraMap M A m) :
    Lie.GaloisTestAlgebra τ A →ₐ[M] A where
  toRingHom := (θ.toRingHom : A →+* A)
  commutes' := hθ

section Group

variable (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "G_M" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k M)) G

/-- Untwisting the twisted test point of `t` gives the point whose original
point is the image of that of `t` under the endomorphism. -/
private theorem affineMap_untwist_galoisTestPoint (θ : A →ₐ[k] A)
    (hθ : ∀ m, θ (algebraMap M A (τ m)) = algebraMap M A m)
    (t t₀ : Lie.AffinePoints G_M A)
    (h : Lie.affineMap G θ (Lie.affineBaseChangeEquiv k M G A t) =
      Lie.affineBaseChangeEquiv k M G A t₀) :
    Lie.affineMap G_M (untwistAlgHom k M τ θ hθ) (Lie.galoisTestPoint k M τ A G t) = t₀ := by
  apply (Lie.affineBaseChangeEquiv k M G A).injective
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_galoisTestPoint]
  exact h

end Group

variable (T : CommGroupScheme (Spec (CommRingCat.of k)))

local notation "T_M" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k M)) T

/-- The values of the conjugate of a character on a point are sent, by an
endomorphism undoing the coefficient automorphism, to the values of the
character on any point whose original point is the image of that of the
given one. -/
theorem characterValue_galoisRepresentation_untwist (ψ : characterLattice T_M)
    (θ : A →ₐ[k] A) (hθ : ∀ m, θ (algebraMap M A (τ m)) = algebraMap M A m)
    (t t₀ : Lie.AffinePoints (T_M).toGrp A)
    (h : Lie.affineMap T.toGrp θ (Lie.affineBaseChangeEquiv k M T.toGrp A t) =
      Lie.affineBaseChangeEquiv k M T.toGrp A t₀) :
    Units.map θ.toRingHom.toMonoidHom
        (Lie.characterValue (characterLattice.galoisRepresentation k M T τ ψ) t) =
      Lie.characterValue ψ t₀ := by
  have h1 := Lie.characterValue_galoisRepresentation k M τ A T ψ t
  have h2 := CocharacterDatum.characterValue_affineMap ψ (untwistAlgHom k M τ θ hθ)
    (Lie.galoisTestPoint k M τ A T.toGrp t)
  have h3 := affineMap_untwist_galoisTestPoint k M τ T.toGrp θ hθ t t₀ h
  have h4 := (congrArg (Lie.characterValue ψ) h3).symm.trans h2
  exact (congrArg (Units.map θ.toRingHom.toMonoidHom) h1).trans h4.symm

end Untwist

/-- A coefficient change acts on the underlying scheme morphism by the
spectrum of the ring map. -/
private theorem affineMap_left {k : Type u} [CommRing k]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (y : Lie.AffinePoints G A) :
    (Lie.affineMap G f y).left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ y.left := rfl

private theorem val_eq_of_map_symm {k M : Type u} [Field k] [Field M] [Algebra k M]
    (τ : M ≃ₐ[k] M) (u u' : Mˣ)
    (h : Units.map τ.symm.toAlgHom.toRingHom.toMonoidHom u = u') :
    (u : M) = τ (u' : M) := by
  subst h
  exact (τ.apply_symm_apply (u : M)).symm

private theorem snd_eq_of_map_symm {k M : Type u} [Field k] [Field M] [Algebra k M]
    (τ : M ≃ₐ[k] M) (u u' : (DualNumber M)ˣ)
    (h : Units.map (GeneralLinear.DualNumber.coefficientMap
      τ.symm.toAlgHom.toRingHom).toMonoidHom u = u') :
    (u : DualNumber M).snd = τ (u' : DualNumber M).snd := by
  subst h
  exact (τ.apply_symm_apply (u : DualNumber M).snd).symm

section Tower

variable (k L M : Type u) [Field k] [Field L] [Field M]
  [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
  (S : CommGroupScheme (Spec (CommRingCat.of k)))

local notation "T" => (CommGroupScheme.baseChange (baseMap k L)).obj S
local notation "TM" => (CommGroupScheme.baseChange (baseMap L M)).obj
  ((CommGroupScheme.baseChange (baseMap k L)).obj S)
local notation "SM" => (CommGroupScheme.baseChange (algebraBaseMap k M)).obj S

/-- The tower comparison of the iterated and the direct base change, for
commutative group schemes. -/
private def commTowerIso : TM ≅ SM :=
  CommGroupScheme.isoOfGroupIso (towerBaseChangeIso k L M S.toGrp)

private theorem groupHom_commTowerIso_hom :
    CommGroupScheme.groupHom (commTowerIso k L M S).hom =
      (towerBaseChangeIso k L M S.toGrp).hom := rfl

section Points

variable {A : Type u} [CommRing A] [Algebra M A] [Algebra k A] [IsScalarTower k M A]

omit [Algebra k A] [IsScalarTower k M A] in
/-- A point of the iterated base change, as a point of the direct one. -/
private def towerPoint (s : Lie.AffinePoints (TM).toGrp A) : Lie.AffinePoints (SM).toGrp A :=
  s ≫ (CommGroupScheme.groupHom (commTowerIso k L M S).hom).hom.hom

omit [Algebra k A] [IsScalarTower k M A] in
private theorem characterValue_towerPoint (ψ : characterLattice SM)
    (s : Lie.AffinePoints (TM).toGrp A) :
    Lie.characterValue ((commTowerIso k L M S).hom ≫ ψ) s =
      Lie.characterValue ψ (towerPoint k L M S s) :=
  Lie.characterValue_comp (commTowerIso k L M S).hom ψ s

omit [Algebra k A] [IsScalarTower k M A] in
private theorem towerPoint_left (s : Lie.AffinePoints (TM).toGrp A) :
    (towerPoint k L M S s).left ≫ pullback.fst S.toGrp.X.hom (algebraBaseMap k M) =
      s.left ≫ pullback.fst (T).toGrp.X.hom (baseMap L M) ≫
        pullback.fst S.toGrp.X.hom (baseMap k L) := by
  rw [towerPoint, Over.comp_left, Category.assoc, groupHom_commTowerIso_hom]
  exact congrArg (fun f => s.left ≫ f) (towerBaseChangeIso_hom_fst k L M S.toGrp)

/-- A point of the iterated base change, as a point of the original group with
the same coefficients. -/
private def originalPoint (s : Lie.AffinePoints (TM).toGrp A) : Lie.AffinePoints S.toGrp A :=
  Lie.affineBaseChangeEquiv k M S.toGrp A (towerPoint k L M S s)

private theorem originalPoint_left (s : Lie.AffinePoints (TM).toGrp A) :
    (originalPoint k L M S s).left =
      s.left ≫ pullback.fst (T).toGrp.X.hom (baseMap L M) ≫
        pullback.fst S.toGrp.X.hom (baseMap k L) := by
  rw [originalPoint, Lie.affineBaseChangeEquiv_left]
  exact towerPoint_left k L M S s

private theorem characterValue_untwist_towerPoint (τ : M ≃ₐ[k] M) (ψ : characterLattice SM)
    (θ : A →ₐ[k] A) (hθ : ∀ m, θ (algebraMap M A (τ m)) = algebraMap M A m)
    (s s₀ : Lie.AffinePoints (TM).toGrp A)
    (h : Lie.affineMap S.toGrp θ (originalPoint k L M S s) = originalPoint k L M S s₀) :
    Units.map θ.toRingHom.toMonoidHom (Lie.characterValue
        (characterLattice.galoisRepresentation k M S τ ψ) (towerPoint k L M S s)) =
      Lie.characterValue ψ (towerPoint k L M S s₀) := by
  rw [originalPoint, originalPoint] at h
  exact characterValue_galoisRepresentation_untwist k M τ S ψ θ hθ
    (towerPoint k L M S s) (towerPoint k L M S s₀) h

end Points

omit [Algebra k L] [Algebra L M] [IsScalarTower k L M] in
/-- A character is the conjugate of its inverse conjugate. -/
private theorem galoisRepresentation_inv (τ : M ≃ₐ[k] M) (ψ : characterLattice SM) :
    characterLattice.galoisRepresentation k M S τ
      (characterLattice.galoisRepresentation k M S τ⁻¹ ψ) = ψ := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Every character of the iterated base change comes from a conjugate
character of the direct base change. -/
private theorem commTowerIso_hom_comp (τ : M ≃ₐ[k] M) (χ : characterLattice TM) :
    (commTowerIso k L M S).hom ≫ characterLattice.galoisRepresentation k M S τ
      (characterLattice.galoisRepresentation k M S τ⁻¹ ((commTowerIso k L M S).inv ≫ χ)) = χ := by
  rw [galoisRepresentation_inv, ← Category.assoc, (commTowerIso k L M S).hom_inv_id,
    Category.id_comp]

/-- The values of `χ` on a point are sent to the values of `χ'` on any point
whose original point is the image of that of the given one, for every
endomorphism of a test algebra undoing `τ` on scalars. -/
private def UntwistRelated (τ : M ≃ₐ[k] M) (χ χ' : characterLattice TM) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra M A] [Algebra k A] [IsScalarTower k M A]
    (θ : A →ₐ[k] A) (_ : ∀ m, θ (algebraMap M A (τ m)) = algebraMap M A m)
    (s s₀ : Lie.AffinePoints (TM).toGrp A),
    Lie.affineMap S.toGrp θ (originalPoint k L M S s) = originalPoint k L M S s₀ →
    Units.map θ.toRingHom.toMonoidHom (Lie.characterValue χ s) = Lie.characterValue χ' s₀

/-- The untwisting formula for characters of the direct base change, read on
the iterated base change. -/
private theorem untwistRelated_comp (τ : M ≃ₐ[k] M) (ψ : characterLattice SM) :
    UntwistRelated k L M S τ
      ((commTowerIso k L M S).hom ≫ characterLattice.galoisRepresentation k M S τ ψ)
      ((commTowerIso k L M S).hom ≫ ψ) := by
  intro A _ _ _ _ θ hθ s s₀ h
  rw [characterValue_towerPoint, characterValue_towerPoint]
  exact characterValue_untwist_towerPoint k L M S τ ψ θ hθ s s₀ h

/-- Every character of the iterated base change has a conjugate character
related to it by untwisting. -/
private theorem exists_untwistRelated (τ : M ≃ₐ[k] M) (χ : characterLattice TM) :
    ∃ χ' : characterLattice TM, UntwistRelated k L M S τ χ χ' := by
  refine ⟨(commTowerIso k L M S).hom ≫ characterLattice.galoisRepresentation k M S τ⁻¹
      ((commTowerIso k L M S).inv ≫ χ), ?_⟩
  have h := untwistRelated_comp k L M S τ
    (characterLattice.galoisRepresentation k M S τ⁻¹ ((commTowerIso k L M S).inv ≫ χ))
  rw [commTowerIso_hom_comp] at h
  exact h

section Light

variable {A : Type u} [CommRing A] [Algebra M A]

/-- A ring endomorphism of an `M`-algebra undoing `τ` on scalars is an
algebra endomorphism over the fixed field, for the algebra structure
through `M`. -/
private def compAlgHom (τ : M ≃ₐ[k] M) (φ : A →+* A)
    (hφ : ∀ m, φ (algebraMap M A (τ m)) = algebraMap M A m) :
    @AlgHom k A A _ _ _ (Algebra.compHom A (algebraMap k M))
      (Algebra.compHom A (algebraMap k M)) :=
  @AlgHom.mk k A A _ _ _ (Algebra.compHom A (algebraMap k M))
    (Algebra.compHom A (algebraMap k M)) φ
    (fun c => by
      have h := hφ (algebraMap k M c)
      rw [τ.commutes] at h
      exact h)

private theorem compAlgHom_toRingHom (τ : M ≃ₐ[k] M) (φ : A →+* A)
    (hφ : ∀ m, φ (algebraMap M A (τ m)) = algebraMap M A m) :
    @AlgHom.toRingHom k A A _ _ _ (Algebra.compHom A (algebraMap k M))
      (Algebra.compHom A (algebraMap k M)) (compAlgHom k M τ φ hφ) = φ := rfl

/-- The untwisting relation for ring endomorphisms and for points compared
through their projections to the original group scheme. -/
private theorem untwistRelated_light (τ : M ≃ₐ[k] M) (χ χ' : characterLattice TM)
    (h : UntwistRelated k L M S τ χ χ') (φ : A →+* A)
    (hφ : ∀ m, φ (algebraMap M A (τ m)) = algebraMap M A m)
    (s s₀ : Lie.AffinePoints (TM).toGrp A)
    (hs : Spec.map (CommRingCat.ofHom φ) ≫ s.left ≫
        pullback.fst (T).toGrp.X.hom (baseMap L M) ≫ pullback.fst S.toGrp.X.hom (baseMap k L) =
      s₀.left ≫ pullback.fst (T).toGrp.X.hom (baseMap L M) ≫
        pullback.fst S.toGrp.X.hom (baseMap k L)) :
    Units.map φ.toMonoidHom (Lie.characterValue χ s) = Lie.characterValue χ' s₀ := by
  let _ : Algebra k A := Algebra.compHom A (algebraMap k M)
  have _ : IsScalarTower k M A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine h A (compAlgHom k M τ φ hφ) hφ s s₀ ?_
  apply Over.OverMorphism.ext
  rw [affineMap_left, originalPoint_left, originalPoint_left, compAlgHom_toRingHom]
  exact hs

end Light

local notation "geomPt(" g ")" => (rationalCoeffEquiv M
  (baseChanged L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp)
  (rationalExtend L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp g))

omit [Algebra k M] [IsScalarTower k L M] in
private theorem geometricPoint_fst (g : rationalPoints (T).toGrp) :
    (geomPt(g)).left ≫ pullback.fst (T).toGrp.X.hom (baseMap L M) ≫
        pullback.fst S.toGrp.X.hom (baseMap k L) =
      baseMap L M ≫ (baseChangeCoeffEquiv k L S.toGrp g).left := by
  rw [rationalCoeffEquiv_left, ← Category.assoc]
  have h := rationalExtend_fst L M (T).toGrp g
  rw [h, Category.assoc, baseChangeCoeffEquiv_left]

private theorem conjugate_left (σ : L ≃ₐ[k] L)
    (y : affinePoints S.toGrp (CommAlgCat.of k L)) :
    (GaloisPoint.conjugate k L S.toGrp σ y).left =
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ y.left := rfl

omit [IsScalarTower k L M] in
private theorem spec_conjugate_point (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M)
    (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x))
    {Y : Scheme.{u}} (y : Spec (CommRingCat.of L) ⟶ Y) :
    Spec.map (CommRingCat.ofHom τ.symm.toAlgHom.toRingHom) ≫ baseMap L M ≫
        Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ y =
      baseMap L M ≫ y := by
  have hr : CommRingCat.ofHom σ.toAlgHom.toRingHom ≫ CommRingCat.ofHom (algebraMap L M) ≫
      CommRingCat.ofHom τ.symm.toAlgHom.toRingHom = CommRingCat.ofHom (algebraMap L M) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change τ.symm (algebraMap L M (σ x)) = algebraMap L M x
    rw [← hτ x, τ.symm_apply_apply]
  have hs := congrArg Spec.map hr
  rw [Spec.map_comp, Spec.map_comp] at hs
  rw [← Category.assoc, ← Category.assoc, hs]

private theorem pointValue_untwist (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M)
    (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x)) (χ χ' : characterLattice TM)
    (h : UntwistRelated k L M S τ χ χ') (g : rationalPoints (T).toGrp) :
    Units.map τ.symm.toAlgHom.toRingHom.toMonoidHom
        (Lie.characterValue χ (geomPt(rationalConjugate k L S.toGrp σ g))) =
      Lie.characterValue χ' (geomPt(g)) := by
  refine untwistRelated_light k L M S τ χ χ' h _ ?_ _ _ ?_
  · exact fun m => τ.symm_apply_apply m
  · rw [geometricPoint_fst, geometricPoint_fst, baseChangeCoeffEquiv_rationalConjugate,
      conjugate_left]
    exact spec_conjugate_point k L M σ τ hτ _

variable [IsAffineHom S.toGrp.X.hom]

private local instance baseChangedAffineHom : IsAffineHom (T).toGrp.X.hom := by
  change IsAffineHom (pullback.snd S.toGrp.X.hom (baseMap k L))
  infer_instance

private local instance iteratedAffineHom : IsAffineHom (TM).toGrp.X.hom := by
  change IsAffineHom (pullback.snd (T).toGrp.X.hom (baseMap L M))
  infer_instance

local notation "geomTan(" x ")" =>
  ((Lie.kernelBaseChangeLinearEquiv L M
    ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp M).symm
    (lieKernelMapLinear ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp
      (Algebra.ofId L M) x))

omit [Algebra k M] [IsScalarTower k L M] in
private theorem geometricTangent_point (x : Additive (lieKernel (T).toGrp L)) :
    Lie.affineBaseChangeEquiv L M (T).toGrp (DualNumber M) (geomTan(x)).toMul.val =
      Lie.affineMap (T).toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of L) (Algebra.ofId L M)) x.toMul.val :=
  congrArg (fun z : Additive (lieKernel (T).toGrp M) => z.toMul.val)
    ((Lie.kernelBaseChangeLinearEquiv L M (T).toGrp M).apply_symm_apply
      (lieKernelMapLinear (T).toGrp (Algebra.ofId L M) x))

omit [Algebra k M] [IsScalarTower k L M] in
private theorem geometricTangent_fst (x : Additive (lieKernel (T).toGrp L))
    {Z : Scheme.{u}} (g : (T).toGrp.X.left ⟶ Z) :
    (geomTan(x)).toMul.val.left ≫ pullback.fst (T).toGrp.X.hom (baseMap L M) ≫ g =
      Spec.map (CommRingCat.ofHom
        (GeneralLinear.DualNumber.coefficientMap (algebraMap L M))) ≫ x.toMul.val.left ≫ g := by
  have h : (Lie.affineBaseChangeEquiv L M (T).toGrp (DualNumber M)
        (geomTan(x)).toMul.val).left =
      (Lie.affineMap (T).toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of L) (Algebra.ofId L M)) x.toMul.val).left :=
    congrArg (fun y : Lie.AffinePoints (T).toGrp (DualNumber M) => y.left)
      (geometricTangent_point k L M S x)
  rw [Lie.affineBaseChangeEquiv_left, affineMap_left] at h
  rw [← Category.assoc, ← Category.assoc (Spec.map _)]
  exact congrArg (fun m => m ≫ g) h

private theorem galoisTangent_point (σ : L ≃ₐ[k] L) (x : Additive (lieKernel (T).toGrp L)) :
    Lie.affineBaseChangeEquiv k L S.toGrp (DualNumber L)
        (Lie.baseChangeGaloisEquiv k L S.toGrp σ x :
          Additive (lieKernel (T).toGrp L)).toMul.val =
      Lie.affineMap S.toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of k) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv k L S.toGrp (DualNumber L) x.toMul.val) :=
  congrArg (fun z : Additive (lieKernel S.toGrp L) => z.toMul.val)
    ((Lie.kernelBaseChangeLinearEquiv k L S.toGrp L).apply_symm_apply
      (lieKernelMapLinear S.toGrp σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k L S.toGrp L x)))

private theorem galoisTangent_fst (σ : L ≃ₐ[k] L) (x y : Additive (lieKernel (T).toGrp L))
    (hy : y = Lie.baseChangeGaloisEquiv k L S.toGrp σ x) :
    y.toMul.val.left ≫ pullback.fst S.toGrp.X.hom (baseMap k L) =
      Spec.map (CommRingCat.ofHom
        (GeneralLinear.DualNumber.coefficientMap σ.toAlgHom.toRingHom)) ≫
        x.toMul.val.left ≫ pullback.fst S.toGrp.X.hom (baseMap k L) := by
  subst hy
  have h : (Lie.affineBaseChangeEquiv k L S.toGrp (DualNumber L)
        (Lie.baseChangeGaloisEquiv k L S.toGrp σ x :
          Additive (lieKernel (T).toGrp L)).toMul.val).left =
      (Lie.affineMap S.toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of k) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv k L S.toGrp (DualNumber L) x.toMul.val)).left :=
    congrArg (fun y : Lie.AffinePoints S.toGrp (DualNumber L) => y.left)
      (galoisTangent_point k L S σ x)
  rw [Lie.affineBaseChangeEquiv_left, affineMap_left, Lie.affineBaseChangeEquiv_left] at h
  exact h

omit [IsScalarTower k L M] [IsAffineHom S.toGrp.X.hom] in
private theorem spec_conjugate_tangent (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M)
    (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x))
    {Y : Scheme.{u}} (y : Spec (CommRingCat.of (DualNumber L)) ⟶ Y) :
    Spec.map (CommRingCat.ofHom
          (GeneralLinear.DualNumber.coefficientMap τ.symm.toAlgHom.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom
          (GeneralLinear.DualNumber.coefficientMap (algebraMap L M))) ≫
        Spec.map (CommRingCat.ofHom
          (GeneralLinear.DualNumber.coefficientMap σ.toAlgHom.toRingHom)) ≫ y =
      Spec.map (CommRingCat.ofHom
          (GeneralLinear.DualNumber.coefficientMap (algebraMap L M))) ≫ y := by
  have hr : CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap σ.toAlgHom.toRingHom) ≫
      CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap L M)) ≫
      CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap τ.symm.toAlgHom.toRingHom) =
      CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap L M)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · change τ.symm (algebraMap L M (σ z.fst)) = algebraMap L M z.fst
      rw [← hτ z.fst, τ.symm_apply_apply]
    · change τ.symm (algebraMap L M (σ z.snd)) = algebraMap L M z.snd
      rw [← hτ z.snd, τ.symm_apply_apply]
  have hs := congrArg Spec.map hr
  rw [Spec.map_comp, Spec.map_comp] at hs
  rw [← Category.assoc, ← Category.assoc, hs]

private theorem tangentValue_untwist (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M)
    (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x)) (χ χ' : characterLattice TM)
    (h : UntwistRelated k L M S τ χ χ') (x : Additive (lieKernel (T).toGrp L)) :
    Units.map (GeneralLinear.DualNumber.coefficientMap τ.symm.toAlgHom.toRingHom).toMonoidHom
        (Lie.characterValue χ
          (geomTan(Lie.baseChangeGaloisEquiv k L S.toGrp σ x)).toMul.val) =
      Lie.characterValue χ' (geomTan(x)).toMul.val := by
  refine untwistRelated_light k L M S τ χ χ' h _ ?_ _ _ ?_
  · exact fun m => TrivSqZeroExt.ext (τ.symm_apply_apply m) (map_zero _)
  · rw [geometricTangent_fst, geometricTangent_fst, galoisTangent_fst k L S σ x _ rfl]
    exact spec_conjugate_tangent k L M σ τ hτ _

/-- Let `S` be a commutative group scheme over `k` with affine structure
morphism, `L/k` and `M/L` field extensions, `σ` an automorphism of `L/k` and
`τ` an automorphism of `M/k` extending it. For every character `χ` of the
iterated base change `(S_L)_M` there is a character `χ'` of `(S_L)_M` such
that the value of `χ` on the geometric extension of a conjugate point, or of a
conjugate tangent vector, is the image under `τ` of the value of `χ'` on the
geometric extension of the original one. -/
theorem exists_characterValue_galois (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M)
    (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x)) (χ : characterLattice TM) :
    ∃ χ' : characterLattice TM,
      (∀ g : rationalPoints (T).toGrp,
        (Lie.characterValue χ (rationalCoeffEquiv M (baseChanged L M (T).toGrp)
            (rationalExtend L M (T).toGrp (rationalConjugate k L S.toGrp σ g))) : M) =
          τ (Lie.characterValue χ' (rationalCoeffEquiv M (baseChanged L M (T).toGrp)
            (rationalExtend L M (T).toGrp g)) : M)) ∧
      ∀ x : Additive (lieKernel (T).toGrp L),
        (Lie.characterValue χ
            ((Lie.kernelBaseChangeLinearEquiv L M (T).toGrp M).symm
              (lieKernelMapLinear (T).toGrp (Algebra.ofId L M)
                (Lie.baseChangeGaloisEquiv k L S.toGrp σ x))).toMul.val).val.snd =
          τ (Lie.characterValue χ'
            ((Lie.kernelBaseChangeLinearEquiv L M (T).toGrp M).symm
              (lieKernelMapLinear (T).toGrp (Algebra.ofId L M) x)).toMul.val).val.snd := by
  obtain ⟨χ', h⟩ := exists_untwistRelated k L M S τ χ
  refine ⟨χ', fun g => ?_, fun x => ?_⟩
  · exact val_eq_of_map_symm τ _ _ (pointValue_untwist k L M S σ τ hτ χ χ' h g)
  · exact snd_eq_of_map_symm τ _ _ (tangentValue_untwist k L M S σ τ hτ χ χ' h x)

end Tower

/-- The character values of Galois-conjugate points and tangent vectors in a
tower of base changes: `GaloisTowerCharacterValueStatement` holds. -/
theorem galoisTowerCharacterValue : GaloisTowerCharacterValueStatement.{u} :=
  fun k L M _ _ _ _ _ _ _ S _ σ τ hτ χ => exists_characterValue_galois k L M S σ τ hτ χ

end Langlands.GroupScheme.GaloisPointComparison
