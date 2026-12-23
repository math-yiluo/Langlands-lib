import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.Endoscopy.TransferFactor.CanonicalTitsProduct

/-! # Products over changes of positive roots in the splitting invariant -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Splitting

universe u

/-- For three positive systems, the two successive products differ from the direct
one by the signs of the roots changing sign twice. -/
theorem change_product {I T : Type*} [Finite I] [CommGroup T]
    (P Q R : I → Prop) (opp : I ≃ I)
    (hP : ∀ i, P (opp i) ↔ ¬ P i) (hQ : ∀ i, Q (opp i) ↔ ¬ Q i)
    (hR : ∀ i, R (opp i) ↔ ¬ R i) (x s : I → T)
    (hx : ∀ i, x i * x (opp i) * s i = 1) :
    (∏ᶠ i : I, ∏ᶠ _ : P i ∧ ¬ Q i, x i) *
      (∏ᶠ i : I, ∏ᶠ _ : Q i ∧ ¬ R i, x i) *
      (∏ᶠ i : I, ∏ᶠ _ : P i ∧ ¬ Q i ∧ R i, s i) =
      ∏ᶠ i : I, ∏ᶠ _ : P i ∧ ¬ R i, x i := by
  classical
  let := Fintype.ofFinite I
  have split : (∏ᶠ i : I, ∏ᶠ _ : Q i ∧ ¬ R i, x i) =
      (∏ᶠ i : I, ∏ᶠ _ : P i ∧ Q i ∧ ¬ R i, x i) *
      (∏ᶠ i : I, ∏ᶠ _ : ¬ P i ∧ Q i ∧ ¬ R i, x i) := by
    simp only [finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : P i <;> simp [hi, finprod_eq_if]
  rw [split, ← finprod_comp_equiv opp (f := fun i => ∏ᶠ _ : ¬ P i ∧ Q i ∧ ¬ R i, x i)]
  simp only [finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hp : P i <;> by_cases hq : Q i <;> by_cases hr : R i <;>
    simp [finprod_eq_if, hP, hQ, hR, hp, hq, hr, hx]

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- Evaluation of the coroot at a field unit. -/
def corootValue (i : p.rootIndex) : Kˣ →* rationalPoints p.torus.toGrp :=
  (rationalPoints.map (CommGroupScheme.groupHom (p.rootDatum.coroot i))).comp
    (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm.toMonoidHom

/-- The torus component of the corrected section for a family of coefficients. -/
def torusPart (A : p.rootIndex → Kˣ) (w : p.rootDatum.weylGroup) :
    rationalPoints p.torus.toGrp :=
  ∏ᶠ (i : p.rootIndex) (_ : p.base.IsPos i ∧ ¬ p.base.IsPos ((w⁻¹).val.indexEquiv i)),
    corootValue p i (A i)

/-- The opposite root contributes the inverse cocharacter. -/
theorem corootValue_neg (i : p.rootIndex) (c : Kˣ) :
    corootValue p (p.rootDatum.reflectionPerm i i) c = (corootValue p i c)⁻¹ := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c
  change (evalPoint x (p.rootDatum.coroot _)).toMul =
    ((evalPoint x (p.rootDatum.coroot i)).toMul)⁻¹
  rw [p.rootDatum.coroot_eq_neg_iff.mpr rfl, map_neg]
  rfl

/-- The Weyl permutation commutes with taking the opposite root. -/
theorem index_neg (w : p.rootDatum.Aut) (i : p.rootIndex) :
    w.indexEquiv (p.rootDatum.reflectionPerm i i) =
      p.rootDatum.reflectionPerm (w.indexEquiv i) (w.indexEquiv i) := by
  apply p.rootDatum.root_eq_neg_iff.mp
  rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul,
    p.rootDatum.root_eq_neg_iff.mpr rfl, smul_neg]

/-- The product identity for the torus factors after transporting both inversion
sets to the first positive system. -/
theorem torusPart_product (A : p.rootIndex → Kˣ)
    (hA : ∀ i, A (p.rootDatum.reflectionPerm i i) = -A i)
    (u v : p.rootDatum.weylGroup) :
    torusPart p A u *
      (∏ᶠ (i : p.rootIndex) (_ : p.base.IsPos ((u⁻¹).val.indexEquiv i) ∧
          ¬ p.base.IsPos (((u * v)⁻¹).val.indexEquiv i)), corootValue p i (A i)) *
      (∏ᶠ (i : p.rootIndex) (_ : p.base.IsPos i ∧ ¬ p.base.IsPos ((u⁻¹).val.indexEquiv i) ∧
          p.base.IsPos (((u * v)⁻¹).val.indexEquiv i)), corootValue p i (-1)) =
      torusPart p A (u * v) := by
  let := p.rootDatum.indexNeg
  have hn (i : p.rootIndex) : p.base.IsPos (p.rootDatum.reflectionPerm i i) ↔
      ¬ p.base.IsPos i := RootPairing.Base.IsPos.neg_iff_not p.base i
  refine change_product p.base.IsPos (fun i => p.base.IsPos ((u⁻¹).val.indexEquiv i))
    (fun i => p.base.IsPos (((u * v)⁻¹).val.indexEquiv i)) (Equiv.neg p.rootIndex)
    hn (fun i => ?_) (fun i => ?_) (fun i => corootValue p i (A i))
    (fun i => corootValue p i (-1)) (fun i => ?_)
  · change p.base.IsPos ((u⁻¹).val.indexEquiv (p.rootDatum.reflectionPerm i i)) ↔ _
    rw [index_neg, hn]
  · change p.base.IsPos (((u * v)⁻¹).val.indexEquiv (p.rootDatum.reflectionPerm i i)) ↔ _
    rw [index_neg, hn]
  · change corootValue p i (A i) *
        corootValue p (p.rootDatum.reflectionPerm i i) (A (p.rootDatum.reflectionPerm i i)) *
        corootValue p i (-1) = 1
    rw [hA, corootValue_neg, mul_right_comm, ← map_mul, mul_neg_one, mul_inv_cancel]

local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

/-- The normalizing automorphism sends a coroot to the coroot indexed by the
Weyl action on the corresponding root. -/
theorem coroot_comp_normalizingAut (g : normalizerPoints p.inclusion)
    (w : p.rootDatum.weylGroup) (hw : weylAction p.inclusion g = w.val.weightEquiv)
    (i : p.rootIndex) :
    p.rootDatum.coroot i ≫ (normalizingAut p.inclusion g).hom =
      p.rootDatum.coroot (w.val.indexEquiv i) := by
  apply p.rootDatum.toLinearMap.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  obtain ⟨χ, rfl⟩ := w.val.weightEquiv.surjective χ
  change p.rootDatum.toLinearMap (w.val.weightEquiv χ) _ =
    p.rootDatum.coroot' (w.val.indexEquiv i) (w.val.weightEquiv χ)
  rw [w.val.coroot'_weightEquiv, ← hw]
  change p.rootDatum.toLinearMap ((normalizingAut p.inclusion g).inv ≫ χ) _ =
    p.rootDatum.toLinearMap χ _
  rw [p.isRootDatum.1, latticePairing_apply, latticePairing_apply, Category.assoc,
    Iso.hom_inv_id_assoc]

theorem corootValue_map (g : normalizerPoints p.inclusion) (w : p.rootDatum.weylGroup)
    (hw : weylAction p.inclusion g = w.val.weightEquiv) (i : p.rootIndex) (c : Kˣ) :
    rationalPoints.map (CommGroupScheme.groupHom (normalizingAut p.inclusion g).hom)
      (corootValue p i c) = corootValue p (w.val.indexEquiv i) c := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c
  change (x ≫ (CommGroupScheme.groupHom (p.rootDatum.coroot i)).hom.hom) ≫ _ =
    x ≫ (CommGroupScheme.groupHom (p.rootDatum.coroot _)).hom.hom
  rw [Category.assoc, ← coroot_comp_normalizingAut p g w hw]
  rfl

/-- Transport of a product indexed by a predicate on a finite type. -/
theorem map_product {I J M N : Type*} [Finite I] [CommMonoid M] [CommMonoid N]
    (f : M →* N) (e : I ≃ J) {P : I → Prop} {Q : J → Prop} {x : I → M} {y : J → N}
    (hp : ∀ i, P i ↔ Q (e i)) (hx : ∀ i, f (x i) = y (e i)) :
    f (∏ᶠ i : I, ∏ᶠ _ : P i, x i) = ∏ᶠ j : J, ∏ᶠ _ : Q j, y j := by
  rw [f.map_finprod (Set.toFinite _), ← finprod_comp_equiv e]
  apply finprod_congr
  intro i
  rw [MonoidHom.map_finprod_Prop]
  exact finprod_congr_Prop (propext (hp i)) fun _ => hx i

/-- The representative corrected by the torus product. -/
def corrected (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (A : p.rootIndex → Kˣ) (w : p.rootDatum.weylGroup) : rationalPoints G :=
  rationalPoints.map p.inclusion (torusPart p A w) * (n w).val

theorem corrected_mul (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (hn : IsCanonicalTitsSection p n) (A B : p.rootIndex → Kˣ)
    (hA : ∀ i, A (p.rootDatum.reflectionPerm i i) = -A i)
    (u v : p.rootDatum.weylGroup) (hu : weylAction p.inclusion (n u) = u.val.weightEquiv)
    (hB : ∀ i, B i = A (u.val.indexEquiv i)) :
    corrected p n A u * corrected p n B v = corrected p n A (u * v) := by
  let φ := rationalPoints.map (CommGroupScheme.groupHom (normalizingAut p.inclusion (n u)).hom)
  have hmap : φ (torusPart p B v) =
      ∏ᶠ (i : p.rootIndex) (_ : p.base.IsPos ((u⁻¹).val.indexEquiv i) ∧
          ¬ p.base.IsPos (((u * v)⁻¹).val.indexEquiv i)), corootValue p i (A i) := by
    apply map_product φ u.val.indexEquiv
    · intro i
      rw [mul_inv_rev]
      change _ ↔ p.base.IsPos (u.val.indexEquiv.symm (u.val.indexEquiv i)) ∧
        ¬p.base.IsPos ((v⁻¹).val.indexEquiv (u.val.indexEquiv.symm (u.val.indexEquiv i)))
      rw [Equiv.symm_apply_apply]
    · intro i
      rw [hB]
      exact corootValue_map p (n u) u hu i _
  let inc := rationalPoints.map p.inclusion
  have hconj : (n u).val * inc (torusPart p B v) = inc (φ (torusPart p B v)) * (n u).val :=
    (mul_inv_eq_iff_eq_mul.mp (p.conj_map_inclusion (n u) _))
  unfold corrected
  rw [← mul_assoc, mul_assoc (inc _), hconj, ← mul_assoc, mul_assoc _ (n u).val,
    hn.2.2, ← mul_assoc, ← map_mul, ← map_mul, hmap]
  exact congrArg (fun t => inc t * (n (u * v)).val) (torusPart_product p A hA u v)

end Langlands.Endoscopy.TransferFactor.Splitting
