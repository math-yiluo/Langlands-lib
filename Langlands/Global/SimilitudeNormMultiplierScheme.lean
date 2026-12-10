import Langlands.Global.SimilitudeNormMultiplierNaturality
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.Products
import Langlands.AbelianScheme.Kernel

/-! # The norm and multiplier scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme Langlands.ReducedNorm Langlands.Shimura

section Target

variable (k F E : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "Base" => Spec (CommRingCat.of k)

private abbrev sections (T : Over Base) : CommAlgCat (CommRingCat.of k) :=
  ((algΓ (CommRingCat.of k)).obj T).unop

local notation "Sections" T => sections k T

private abbrev centerUnitScheme : GroupScheme Base :=
  AffineWeil.groupScheme k F (WeilGm.groupScheme (CommRingCat.of F) E)

private def centerUnitPoints (T : Over Base) :
    (T ⟶ (centerUnitScheme k F E).X) ≃* (E ⊗[F] (F ⊗[k] Sections T))ˣ :=
  (Corepresented.pointsEquiv _ (AffineWeil.corepresentableBy k F
    (WeilGm.groupScheme (CommRingCat.of F) E)) T).trans
      (Corepresented.affinePointsEquiv _ (WeilGm.corepresentableBy (CommRingCat.of F) E)
        ((AffineWeil.tensorFunctor k F).obj (Sections T)))

omit [Algebra.IsSeparable F E] in
private theorem centerUnitPoints_naturality {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (centerUnitScheme k F E).X) :
    centerUnitPoints k F E T' (a ≫ x) =
      Units.map (Algebra.TensorProduct.lTensor (S := E) E
        (Algebra.TensorProduct.lTensor (S := F) F
          ((algΓ (CommRingCat.of k)).map a).unop.hom)).toMonoidHom (centerUnitPoints k F E T x) := by
  simp only [centerUnitPoints, MulEquiv.trans_apply, Corepresented.pointsEquiv_naturality]
  exact Corepresented.affinePointsEquiv_naturality _ _
    ((AffineWeil.tensorFunctor k F).map ((algΓ (CommRingCat.of k)).map a).unop) _

private def ambientPoints (T : Over Base) :
    (T ⟶ (centerUnitScheme k F E ⊗ (Gm Base).toGrp).X) ≃*
      (E ⊗[F] (F ⊗[k] Sections T))ˣ × (Sections T)ˣ :=
  (productPointsEquiv _ _ T).trans
    ((centerUnitPoints k F E T).prodCongr (Gm.pointsEquiv Base T))

variable (R : Type u) [CommRing R] [Algebra k R]

private abbrev multiplierScalar : Rˣ →* (E ⊗[F] (F ⊗[k] R))ˣ :=
  (scalarCoefficientUnit F E (F ⊗[k] R)).comp (scalarCoefficientUnit k F R)

private def normEquation (n : ℕ) :
    (E ⊗[F] (F ⊗[k] R))ˣ × Rˣ →* (E ⊗[F] (F ⊗[k] R))ˣ where
  toFun p := p.1 * conjugateCoefficientUnit F E (F ⊗[k] R) p.1 /
    (multiplierScalar k F E R p.2) ^ n
  map_one' := by simp
  map_mul' p q := by
    change (p.1 * q.1) * conjugateCoefficientUnit F E (F ⊗[k] R) (p.1 * q.1) /
        (multiplierScalar k F E R (p.2 * q.2)) ^ n =
      (p.1 * conjugateCoefficientUnit F E (F ⊗[k] R) p.1 /
        (multiplierScalar k F E R p.2) ^ n) *
      (q.1 * conjugateCoefficientUnit F E (F ⊗[k] R) q.1 /
        (multiplierScalar k F E R q.2) ^ n)
    rw [map_mul, map_mul,
      mul_pow (multiplierScalar k F E R p.2) (multiplierScalar k F E R q.2) n,
      mul_mul_mul_comm p.1 q.1]
    exact (div_mul_div_comm
      (p.1 * conjugateCoefficientUnit F E (F ⊗[k] R) p.1)
      ((multiplierScalar k F E R p.2) ^ n)
      (q.1 * conjugateCoefficientUnit F E (F ⊗[k] R) q.1)
      ((multiplierScalar k F E R q.2) ^ n)).symm

omit [FiniteDimensional k F] [FiniteDimensional F E] in
private theorem normEquation_eq_one (n : ℕ) (p : (E ⊗[F] (F ⊗[k] R))ˣ × Rˣ) :
    normEquation k F E R n p = 1 ↔ p ∈ restrictedNormMultiplierTarget k F E R n := by
  rw [mem_restrictedNormMultiplierTarget]
  exact div_eq_one

private abbrev centerUnitMap {R' : Type u} [CommRing R'] [Algebra k R'] (a : R →ₐ[k] R') :
    (E ⊗[F] (F ⊗[k] R))ˣ →* (E ⊗[F] (F ⊗[k] R'))ˣ :=
  Units.map (Algebra.TensorProduct.lTensor (S := E) E
    (Algebra.TensorProduct.lTensor (S := F) F a)).toMonoidHom

omit [Algebra.IsSeparable F E] in
private theorem ambientPoints_naturality {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (centerUnitScheme k F E ⊗ (Gm Base).toGrp).X) :
    ambientPoints k F E T' (a ≫ x) =
      (centerUnitMap k F E (Sections T) ((algΓ (CommRingCat.of k)).map a).unop.hom
        (ambientPoints k F E T x).1,
        Units.map ((algΓ (CommRingCat.of k)).map a).unop.hom.toMonoidHom
          (ambientPoints k F E T x).2) := by
  simp only [ambientPoints, MulEquiv.trans_apply, productPointsEquiv_naturality]
  apply Prod.ext
  · exact centerUnitPoints_naturality k F E a _
  · exact Gm.pointsEquiv_naturality Base a _

omit [FiniteDimensional k F] [FiniteDimensional F E] in
private theorem normEquation_naturality {R' : Type u} [CommRing R'] [Algebra k R']
    (a : R →ₐ[k] R') (n : ℕ) (p : (E ⊗[F] (F ⊗[k] R))ˣ × Rˣ) :
    normEquation k F E R' n (centerUnitMap k F E R a p.1, Units.map a.toMonoidHom p.2) =
      centerUnitMap k F E R a (normEquation k F E R n p) := by
  have hconj : conjugateCoefficientUnit F E (F ⊗[k] R') (centerUnitMap k F E R a p.1) =
      centerUnitMap k F E R a (conjugateCoefficientUnit F E (F ⊗[k] R) p.1) := by
    apply Units.ext
    let c := (Langlands.GroupScheme.SU3Root.conjugation F E).toAlgHom
    let t := Algebra.TensorProduct.lTensor (S := F) F a
    change (Algebra.TensorProduct.map c (AlgHom.id F _)).comp
        (Algebra.TensorProduct.map (AlgHom.id F E) t) p.1.val =
      (Algebra.TensorProduct.map (AlgHom.id F E) t).comp
        (Algebra.TensorProduct.map c (AlgHom.id F _)) p.1.val
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
    simp only [AlgHom.id_comp, AlgHom.comp_id]
  have hscalar : multiplierScalar k F E R' (Units.map a.toMonoidHom p.2) =
      centerUnitMap k F E R a (multiplierScalar k F E R p.2) := Units.ext rfl
  simp only [normEquation, MonoidHom.coe_mk, OneHom.coe_mk, map_div, map_mul, map_pow]
  rw [hconj, hscalar]

private def normEquationPoint (n : ℕ) (T : Over Base) :
    (T ⟶ (centerUnitScheme k F E ⊗ (Gm Base).toGrp).X) →*
      (T ⟶ (centerUnitScheme k F E).X) :=
  (centerUnitPoints k F E T).symm.toMonoidHom.comp
    ((normEquation k F E (Sections T) n).comp (ambientPoints k F E T).toMonoidHom)

private theorem normEquationPoint_naturality (n : ℕ) {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (centerUnitScheme k F E ⊗ (Gm Base).toGrp).X) :
    normEquationPoint k F E n T' (a ≫ x) = a ≫ normEquationPoint k F E n T x := by
  apply (centerUnitPoints k F E T').injective
  rw [centerUnitPoints_naturality]
  simp only [normEquationPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [ambientPoints_naturality]
  exact normEquation_naturality k F E (Sections T) ((algΓ (CommRingCat.of k)).map a).unop.hom n _

private def normEquationHom (n : ℕ) :
    centerUnitScheme k F E ⊗ (Gm Base).toGrp ⟶ centerUnitScheme k F E :=
  homOfPoints (normEquationPoint k F E n) (normEquationPoint_naturality k F E n)

/-- The group scheme where the product of a center unit and its conjugate is
the specified power of the ground multiplier. -/
abbrev restrictedNormMultiplierGroupScheme (n : ℕ) : GroupScheme Base :=
  kernel (normEquationHom k F E n)

set_option synthInstance.maxHeartbeats 100000 in
private theorem mem_pointKernel_iff (n : ℕ) (T : Over Base)
    (x : T ⟶ (centerUnitScheme k F E ⊗ (Gm Base).toGrp).X) :
    x ∈ ((yonedaGrp.map (normEquationHom k F E n)).app (op T)).hom.ker ↔
      ambientPoints k F E T x ∈ restrictedNormMultiplierTarget k F E (Sections T) n := by
  change x ≫ (normEquationHom k F E n).hom.hom =
    (1 : T ⟶ (centerUnitScheme k F E).X) ↔ _
  rw [normEquationHom, comp_homOfPoints, ← normEquation_eq_one]
  change (centerUnitPoints k F E T).symm _ = 1 ↔ _
  rw [MulEquiv.symm_apply_eq, map_one]
  rfl

/-- Points on every test scheme recover the norm and multiplier target on the
test's relative global sections. -/
def restrictedNormMultiplierPointsEquiv (n : ℕ) (T : Over Base) :
    (T ⟶ (restrictedNormMultiplierGroupScheme k F E n).X) ≃*
      restrictedNormMultiplierTarget k F E (Sections T) n :=
  (kernelPointsEquiv (normEquationHom k F E n) T).trans
    { toFun := fun x => ⟨ambientPoints k F E T x.1, (mem_pointKernel_iff k F E n T x.1).mp x.2⟩
      invFun := fun y => ⟨(ambientPoints k F E T).symm y.1,
        (mem_pointKernel_iff k F E n T _).mpr (by simpa only [MulEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x => Subtype.ext ((ambientPoints k F E T).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((ambientPoints k F E T).apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext ((ambientPoints k F E T).map_mul x.1 y.1) }

/-- The point identification commutes with restriction of test schemes. -/
theorem restrictedNormMultiplierPointsEquiv_naturality (n : ℕ) {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (restrictedNormMultiplierGroupScheme k F E n).X) :
    restrictedNormMultiplierPointsEquiv k F E n T' (a ≫ x) =
      restrictedNormMultiplierTargetMap ((algΓ (CommRingCat.of k)).map a).unop.hom n
        (restrictedNormMultiplierPointsEquiv k F E n T x) := by
  apply Subtype.ext
  change ambientPoints k F E T' ((a ≫ x) ≫ (kernelι (normEquationHom k F E n)).hom.hom) = _
  rw [Category.assoc, ambientPoints_naturality]
  rfl

end Target

end Langlands.CentralSimple.UnitaryPoints
