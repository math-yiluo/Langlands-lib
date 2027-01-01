import Langlands.GroupScheme.WeilNormOneComparisonStatement
import Langlands.Algebra.CentralSimple.RelativeNormComparison
import Langlands.GroupScheme.AffineWeilDynamics
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Inner comparison on Weil restrictions of reduced-norm-one groups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme
open CentralSimpleUnits CentralSimple CentralSimple.UnitaryPoints GaloisCocycle
namespace WeilNormOneComparison

section Algebra
variable {k L R S A B : Type u} [Field k] [Field L] [Algebra k L]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]

private abbrev changeRing (A : Type u) [Ring A] [Algebra k A] (f : R →ₐ[k] S) :=
  Algebra.TensorProduct.map f (AlgHom.id k A)

private theorem changeRing_comp (f : L →ₐ[k] R) (t : R →ₐ[k] S) (x : L ⊗[k] A) :
    changeRing A (t.comp f) x = changeRing A t (changeRing A f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

private def extendHom (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) :
    R ⊗[k] A →ₐ[R] R ⊗[k] B :=
  AlgHom.liftEquiv k R A _ ((changeRing B f).comp
    ((e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight))

private theorem extendHom_tmul (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) (r : R) (a : A) :
    extendHom e f (r ⊗ₜ[k] a) = (r ⊗ₜ[k] (1 : B)) * changeRing B f (e (1 ⊗ₜ[k] a)) := by
  rw [extendHom, AlgHom.liftEquiv_tmul, Algebra.smul_def]
  rfl

private theorem extendHom_change (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) (x : L ⊗[k] A) :
    extendHom e f (changeRing A f x) = changeRing B f (e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    change extendHom e f (f l ⊗ₜ[k] a) = _
    rw [extendHom_tmul, show l ⊗ₜ[k] a = l • ((1 : L) ⊗ₜ[k] a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Algebra.smul_def, map_mul]
    rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem extendHom_inv (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) :
    Function.LeftInverse (extendHom e.symm f) (extendHom e f) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    rw [extendHom_tmul, map_mul, extendHom_change, AlgEquiv.symm_apply_apply,
      show extendHom e.symm f (r ⊗ₜ[k] (1 : B)) = r ⊗ₜ[k] (1 : A) from (extendHom e.symm f).commutes r,
      changeRing, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private def extend (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) :
    R ⊗[k] A ≃ₐ[R] R ⊗[k] B :=
  AlgEquiv.ofBijective (extendHom e f) ⟨(extendHom_inv e f).injective,
    (extendHom_inv e.symm f).surjective⟩

private theorem extend_tmul (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) (r : R) (a : A) :
    extend e f (r ⊗ₜ[k] a) = (r ⊗ₜ[k] (1 : B)) * changeRing B f (e (1 ⊗ₜ[k] a)) :=
  extendHom_tmul e f r a

private theorem extend_one_tmul (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R) (a : A) :
    extend e f (1 ⊗ₜ[k] a) = changeRing B f (e (1 ⊗ₜ[k] a)) := by
  rw [extend_tmul, ← Algebra.TensorProduct.one_def, one_mul]

private theorem extend_natural (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (f : L →ₐ[k] R)
    (t : R →ₐ[k] S) (x : R ⊗[k] A) :
    extend e (t.comp f) (changeRing A t x) = changeRing B t (extend e f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    change extend e _ (t r ⊗ₜ[k] a) = _
    rw [extend_tmul, extend_tmul, map_mul, changeRing_comp]
    rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem extend_conj (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (σ : L ≃ₐ[k] L)
    (g : (L ⊗[k] A)ˣ) (h : ∀ x, extend e σ.toAlgHom x = e (↑g * x * ↑g⁻¹))
    (f : L →ₐ[k] R) (x : R ⊗[k] A) :
    extend e f (changeRing A f g * x * changeRing A f ↑g⁻¹) = extend e (f.comp σ.toAlgHom) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    have ha := h (1 ⊗ₜ[k] a)
    rw [extend_one_tmul] at ha
    rw [show r ⊗ₜ[k] a = r • ((1 : R) ⊗ₜ[k] a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], mul_smul_comm, smul_mul_assoc,
      map_smul, map_smul, extend_one_tmul, changeRing_comp, ha,
      show (1 : R) ⊗ₜ[k] a = changeRing A f (1 ⊗ₜ[k] a) by
        rw [changeRing, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply],
      ← map_mul, ← map_mul]
    exact congrArg (r • ·) (extendHom_change e f _)
  | add _ _ hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]

end Algebra

private def onKer {M N P : Type u} [Group M] [Group N] [Group P]
    (e : M ≃* N) (p : M →* P) (q : N →* P) (h : ∀ x, q (e x) = p x) :
    p.ker ≃* q.ker where
  toFun x := ⟨e x, (h x).trans x.property⟩
  invFun y := ⟨e.symm y, by
    rw [MonoidHom.mem_ker, ← h, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e _ _)

open AffineWeil (sectionAlgebra testPointsEquiv)
open Corepresented (affineSectionsIso)

variable (k E A : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]

private abbrev W := AffineWeil.groupScheme k E (normOne E A)

private def tensorUnits (R : Type u) [CommRing R] [Algebra k R] :
    reducedNormOne E A (E ⊗[k] R) ≃* (relativeNorm k E A R).ker :=
  (onKer (Units.mapEquiv (tensorEquiv k E A R).toMulEquiv)
    (relativeNorm k E A R) (reducedNormUnits E A (E ⊗[k] R)) (fun _ => rfl)).symm

private def affine (R : Type u) [CommRing R] [Algebra k R] :
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ (W k E A).X) ≃*
      (relativeNorm k E A R).ker :=
  (AffineWeil.pointsEquiv k E (normOne E A) R).trans
    ((normOneAffinePointsEquiv E A (CommAlgCat.of E (E ⊗[k] R))).trans (tensorUnits k E A R))

private def points (Z : Over (Spec (CommRingCat.of k))) :
    (Z ⟶ (W k E A).X) ≃* (relativeNorm k E A (sectionAlgebra k Z)).ker :=
  (testPointsEquiv k E (normOne E A) Z).trans
    ((normOneAffinePointsEquiv E A (AffineWeil.tensorAlgebra k E Z)).trans
      (tensorUnits k E A (sectionAlgebra k Z)))

omit [FiniteDimensional k E] in
private theorem tensorUnits_apply {R : Type u} [CommRing R] [Algebra k R]
    (x : reducedNormOne E A (E ⊗[k] R)) :
    tensorEquiv k E A R (tensorUnits k E A R x).val.val = x.val.val :=
  (tensorEquiv k E A R).apply_symm_apply _

omit [FiniteDimensional k E] in
private theorem tensorUnits_natural {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (x : (algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E (E ⊗[k] R))) ⟶ (normOne E A).X) :
    (tensorUnits k E A S (normOneAffinePointsEquiv E A _
      ((algSpec (CommRingCat.of E)).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id E E) f)).op ≫ x))).val.val =
      changeRing A f (tensorUnits k E A R (normOneAffinePointsEquiv E A _ x)).val.val := by
  apply (tensorEquiv k E A S).injective
  rw [changeRing, tensorEquiv_naturality]
  rw [tensorUnits_apply, tensorUnits_apply, normOneAffinePointsEquiv_val,
    normOneAffinePointsEquiv_val, Category.assoc, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  rfl

private theorem points_natural {Z Z' : Over (Spec (CommRingCat.of k))} (t : Z' ⟶ Z)
    (x : Z ⟶ (W k E A).X) :
    (points k E A Z' (t ≫ x)).val.val = changeRing A ((algΓ (CommRingCat.of k)).map t).unop.hom
      (points k E A Z x).val.val := by
  simp only [points, MulEquiv.trans_apply, AffineWeil.testPointsEquiv_naturality]
  exact tensorUnits_natural k E A _ _

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem points_affine (R : Type u) [CommRing R] [Algebra k R]
    (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ (W k E A).X) :
    (points k E A _ x).val.val = changeRing A (affineSectionsIso (CommAlgCat.of (CommRingCat.of k) R)).inv.hom
      (weilNormOneTensor k E A R x) := by
  have ht := Corepresented.pointsEquiv_eq_affinePointsEquiv
    (AffineWeil.pointFunctor k E (normOne E A)) (AffineWeil.corepresentableBy k E (normOne E A))
    (CommAlgCat.of (CommRingCat.of k) R) x
  let Z := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))
  refine (congrArg (fun p => (tensorUnits k E A (sectionAlgebra k Z)
    (normOneAffinePointsEquiv E A (AffineWeil.tensorAlgebra k E Z) p)).val.val) ht).trans ?_
  exact tensorUnits_natural k E A (affineSectionsIso (CommAlgCat.of (CommRingCat.of k) R)).inv.hom
    (AffineWeil.pointsEquiv k E (normOne E A) R x)

section Sections
variable {k} {L : Type u} [Field L] [Algebra k L]
  {Z Z' : Over (Spec (CommRingCat.of k))}

private def coeff (a : Z ⟶ cover k L) : L →ₐ[k] sectionAlgebra k Z :=
  ((algΓ (CommRingCat.of k)).map a).unop.hom.comp
    (affineSectionsIso (CommAlgCat.of (CommRingCat.of k) L)).inv.hom

private theorem coeff_comp (t : Z' ⟶ Z) (a : Z ⟶ cover k L) :
    coeff (t ≫ a) = ((algΓ (CommRingCat.of k)).map t).unop.hom.comp (coeff a) := by
  unfold coeff
  rw [Functor.map_comp]
  rfl

private theorem coeff_affine {R : Type u} [CommRing R] [Algebra k R] (f : L →ₐ[k] R) :
    coeff ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) =
      (affineSectionsIso (CommAlgCat.of (CommRingCat.of k) R)).inv.hom.comp f :=
  congrArg CommAlgCat.Hom.hom (Corepresented.affineSectionsIso_inv_naturality
    (R := CommRingCat.of k) (CommAlgCat.ofHom f))

private theorem coeff_arrow (a : Z ⟶ cover k L) (σ : L ≃ₐ[k] L) :
    coeff (a ≫ arrow k L σ) = (coeff a).comp σ.toAlgHom := by
  rw [coeff_comp, arrow, coeff_affine]
  rfl

end Sections

private theorem points_ext {Z : Over (Spec (CommRingCat.of k))} {x y : Z ⟶ (W k E A).X}
    (h : (points k E A Z x).val.val = (points k E A Z y).val.val) : x = y :=
  (points k E A Z).injective (Subtype.ext (Units.ext h))

variable {k E A} {Ω B : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Algebra.IsSeparable k E] [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
    (hn : reducedDegree E A = reducedDegree E B)
    (e : Ω ⊗[k] A ≃ₐ[Ω] Ω ⊗[k] B)
    (he : ∀ a : E, e (1 ⊗ₜ[k] algebraMap E A a) = 1 ⊗ₜ[k] algebraMap E B a)

private def compare {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k Ω) :
    (Z ⟶ (W k E A).X) ≃* (Z ⟶ (W k E B).X) :=
  (points k E A Z).trans ((onKer (Units.mapEquiv (extend e (coeff a)).toMulEquiv)
    (relativeNorm k E A _) (relativeNorm k E B _)
    (((relativeNormComparison (k := k) (Ω := Ω) hn).2 e he).2 _ (coeff a)
      (extend e (coeff a)).toAlgHom (extend_one_tmul e (coeff a)))).trans (points k E B Z).symm)

include hn he
private theorem compare_apply {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k Ω)
    (x : Z ⟶ (W k E A).X) :
    (points k E B Z (compare hn e he a x)).val.val =
      extend e (coeff a) (points k E A Z x).val.val := by
  rw [compare, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

private def comparison : LocalGroupIso (W k E A) (W k E B) (cover k Ω) where
  toFun a := compare hn e he a
  naturality t a x := by
    apply points_ext k E B
    rw [compare_apply, points_natural, points_natural, compare_apply,
      coeff_comp, extend_natural]

omit hn he [Algebra.IsSeparable k E] [IsAlgClosed Ω] in
private theorem pullback_unit (g : (relativeNorm k E A Ω).ker)
    {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k Ω) :
    (points k E A Z (a ≫ (affine k E A Ω).symm g)).val =
      Units.map (changeRing A (coeff a)).toMonoidHom g.val := by
  apply Units.ext
  rw [points_natural, points_affine]
  have hg : weilNormOneTensor k E A Ω ((affine k E A Ω).symm g) = g.val.val :=
    congrArg (fun p => p.val.val) ((affine k E A Ω).apply_symm_apply g)
  rw [hg]
  exact (changeRing_comp _ _ _).symm

private theorem discrepancy (σ : Ω ≃ₐ[k] Ω) :
    ∃ g : cover k Ω ⟶ (W k E A).X,
      ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k Ω) (x : Z ⟶ (W k E A).X),
        compare hn e he a ((a ≫ g) * x * (a ≫ g)⁻¹) = compare hn e he (a ≫ arrow k Ω σ) x := by
  have hd (t : E) : extend e σ.toAlgHom (1 ⊗ₜ[k] algebraMap E A t) =
      1 ⊗ₜ[k] algebraMap E B t := by
    rw [extend_one_tmul, he, changeRing, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  obtain ⟨g, hg, h⟩ := ((relativeNormComparison (k := k) (Ω := Ω) hn).2 e he).1
    (extend e σ.toAlgHom) hd
  let u : (relativeNorm k E A Ω).ker := ⟨g, hg⟩
  refine ⟨(affine k E A Ω).symm u, ?_⟩
  intro Z a x
  apply points_ext k E B
  rw [compare_apply, compare_apply, coeff_arrow, map_mul, map_mul, map_inv,
    Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, pullback_unit]
  exact extend_conj e σ g h (coeff a) _

private theorem compare_affine (R : Type u) [CommRing R] [Algebra k R] (f : Ω →ₐ[k] R)
    (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ (W k E A).X) :
    weilNormOneTensor k E B R
      (compare hn e he ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) x) =
      extend e f (weilNormOneTensor k E A R x) := by
  have h := compare_apply hn e he ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) x
  rw [points_affine, points_affine, coeff_affine, extend_natural] at h
  exact (Algebra.TensorProduct.congr
    (Corepresented.affineSectionsAlgEquiv (CommAlgCat.of (CommRingCat.of k) R)).symm
    (AlgEquiv.refl : B ≃ₐ[k] B)).injective h

end WeilNormOneComparison
open WeilNormOneComparison

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
/-- The geometric algebra comparison induces an inner comparison by restriction to
reduced-norm-one units over every test scheme. -/
theorem weilNormOneComparison : WeilNormOneComparisonStatement.{u} := by
  intro k E Ω A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn e he G H
  exact ⟨comparison hn e he, discrepancy hn e he, fun R _ _ f =>
    ⟨extend e f, extend_one_tmul e f, compare_affine hn e he R f⟩⟩

end Langlands.GroupScheme
