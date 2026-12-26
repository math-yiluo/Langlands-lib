import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # Points of induced tori from single Weil restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.WeilGm

universe u

variable (k : Type u) [Field k] {I : Type u} [Fintype I] [DecidableEq I]
  (B : I → Type u) [∀ i, Field (B i)] [∀ i, Algebra k (B i)]

/-- Distribute scalar extension over a finite product of fields. -/
def factorTensor (R : Type u) [CommRing R] [Algebra k R] :
    (∀ i, B i) ⊗[k] R ≃ₐ[k] (∀ i, B i ⊗[k] R) :=
  (Algebra.TensorProduct.comm k (∀ i, B i) R).trans
    ((Algebra.TensorProduct.piRight k k R B).trans
      (AlgEquiv.piCongrRight fun i => Algebra.TensorProduct.comm k R (B i)))

theorem factorTensor_natural {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (g : R →ₐ[k] S) (x : (∀ i, B i) ⊗[k] R) (i : I) :
    factorTensor k B S (Algebra.TensorProduct.lTensor (S := ∀ j, B j) (∀ j, B j) g x) i =
      Algebra.TensorProduct.lTensor (S := B i) (B i) g (factorTensor k B R x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => simp [factorTensor]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

variable [∀ i, FiniteDimensional k (B i)]

local notation "A" => CommRingCat.of k

/-- Points of the Weil restriction from a finite product are tuples of points. -/
def factorPoints (T : Over (Spec A)) :
    (T ⟶ (groupScheme A (∀ i, B i)).X) ≃* (∀ i, T ⟶ (groupScheme A (B i)).X) :=
  (pointsEquiv A (∀ i, B i) T).trans
    (((Units.mapEquiv (factorTensor k B ((algΓ A).obj T).unop).toMulEquiv).trans
      MulEquiv.piUnits).trans (MulEquiv.piCongrRight fun i => (pointsEquiv A (B i) T).symm))

theorem factorPoints_natural {T T' : Over (Spec A)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme A (∀ i, B i)).X) (i : I) :
    factorPoints k B T' (a ≫ x) i = a ≫ factorPoints k B T x i := by
  apply (pointsEquiv A (B i) T').injective
  rw [pointsEquiv_naturality]
  simp only [factorPoints, MulEquiv.trans_apply, MulEquiv.piCongrRight_apply,
    MulEquiv.apply_symm_apply]
  rw [pointsEquiv_naturality A (∀ i, B i) a x]
  apply Units.ext
  exact factorTensor_natural k B ((algΓ A).map a).unop.hom (pointsEquiv A (∀ i, B i) T x) i

/-- Include one factor, with the identity in every other coordinate. -/
def includePoints (i : I) (T : Over (Spec A)) :
    (T ⟶ (groupScheme A (B i)).X) →* (T ⟶ (groupScheme A (∀ j, B j)).X) :=
  (factorPoints k B T).symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun j => T ⟶ (groupScheme A (B j)).X) i)

theorem factorPoints_includePoints (i : I) (T : Over (Spec A))
    (x : T ⟶ (groupScheme A (B i)).X) :
    factorPoints k B T (includePoints k B i T x) = Pi.mulSingle i x :=
  (factorPoints k B T).apply_symm_apply _

theorem includePoints_natural (i : I) {T T' : Over (Spec A)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme A (B i)).X) :
    includePoints k B i T' (a ≫ x) = a ≫ includePoints k B i T x := by
  apply (factorPoints k B T').injective
  funext j
  rw [factorPoints_natural, factorPoints_includePoints, factorPoints_includePoints]
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, MonObj.comp_one]

/-- Inclusion of the Weil restriction of a single field into that of the product. -/
def includeFactor (i : I) : groupScheme A (B i) ⟶ groupScheme A (∀ j, B j) :=
  homOfPoints (includePoints k B i) (includePoints_natural k B i)

theorem includeFactor_points (i : I) (T : Over (Spec A))
    (x : T ⟶ (groupScheme A (B i)).X) :
    x ≫ (includeFactor k B i).hom.hom = (factorPoints k B T).symm (Pi.mulSingle i x) := by
  rw [includeFactor, comp_homOfPoints]
  rfl

end Langlands.GroupScheme.WeilGm

namespace Langlands.Endoscopy.TorusLLC

open GroupScheme

private theorem pi_ext {I : Type} [Fintype I] [DecidableEq I] (M : I → Type)
    [∀ i, Group (M i)] (χ ψ : (∀ i, M i) →* ℂˣ)
    (h : ∀ i x, χ (Pi.mulSingle i x) = ψ (Pi.mulSingle i x)) : χ = ψ := by
  have aux (s : Finset I) : ∀ x : ∀ i, M i, (∀ i ∉ s, x i = 1) → χ x = ψ x := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have he : x = 1 := funext fun i => hx i (Finset.notMem_empty _)
      rw [he, map_one, map_one]
    | @insert i s hi ih =>
      intro x hx
      let y : ∀ j, M j := Pi.mulSingle i (x i)
      have he : χ (y⁻¹ * x) = ψ (y⁻¹ * x) := by
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          simp [y]
        · simp [y, Pi.mulSingle_eq_of_ne e, hx j (by simp [e, hj])]
      calc
        χ x = χ y * χ (y⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
        _ = ψ y * ψ (y⁻¹ * x) := by rw [he, show χ y = ψ y from h i (x i)]
        _ = ψ x := by rw [← map_mul, mul_inv_cancel_left]
  exact DFunLike.ext _ _ fun x => aux Finset.univ x (by simp)

variable {F : Type} [Field F] {P : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Characters on the points of any induced torus are determined on the images
of single-field Weil restrictions defined using the fixed algebraic closure. -/
theorem induced_character_ext (hP : IsInducedTorus P)
    (χ ψ : rationalPoints P.toGrp →* ℂˣ)
    (h : ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
      (f : (inducedTorus E).toGrp ⟶ P.toGrp) (x : rationalPoints (inducedTorus E).toGrp),
      χ (rationalPoints.map f x) = ψ (rationalPoints.map f x)) : χ = ψ := by
  have hP' := hP
  obtain ⟨K, _, _, _, _, hsplit, _⟩ := hP'
  obtain ⟨I, _, _, D, ⟨e⟩⟩ := WeilProductRestriction.exists_weilGm_iso hP hsplit
  let b : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let B := fun i => (D i).map b
  let hB : ∀ i, FiniteDimensional F (B i) := fun i =>
    Module.Finite.of_surjective ((D i).equivMap b).toLinearEquiv.toLinearMap
      ((D i).equivMap b).surjective
  let a := GroupScheme.CommGroupScheme.toGrpIso (e ≪≫ WeilProductRestriction.mapWeilGmIso b D)
  let S := Over.mk (𝟙 (Spec (CommRingCat.of F)))
  let v := WeilGm.factorPoints F (fun i => B i) S
  let m := (rationalPoints.map a.inv).comp v.symm.toMonoidHom
  have heq : χ.comp m = ψ.comp m := by
    refine pi_ext (fun i => S ⟶ (WeilGm.groupScheme (CommRingCat.of F) (B i)).X)
      (χ.comp m) (ψ.comp m) ?_
    intro i x
    have hi := h (B i) (WeilGm.includeFactor F (fun j => B j) i ≫ a.inv) x
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at hi
    rw [WeilGm.includeFactor_points F (fun j => B j) i S x] at hi
    exact hi
  apply DFunLike.ext
  intro x
  have hm : m (v (rationalPoints.map a.hom x)) = x := by
    simp only [m, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, a.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [← hm]
  exact DFunLike.congr_fun heq _

end Langlands.Endoscopy.TorusLLC
