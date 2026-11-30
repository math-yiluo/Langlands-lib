import Langlands.GroupScheme.IntegralModel.LieLattice
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.IntegralModel.MatrixVector
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Rational.VectorLieCoordinates
import Langlands.GroupScheme.VectorGroupQuotient
import Langlands.GroupScheme.VectorScalarKernel
import Langlands.GroupScheme.VectorMatrixMap
import Langlands.GroupScheme.Lie.BaseChange

/-! # Lie lattices of retargeted and vector integral models -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.IntegralModel

variable {R L : Type u} [CommRing R] [IsDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]

section Retarget

variable {H J : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  [IsAffineHom J.X.hom] (Q : IntegralModel R L J) (e : J ≅ H)

/-- Retargeting along `e` composes the Lie map with the differential of `e`. -/
theorem retarget_lieMap (X : (Q.retarget e).LieModule) :
    (Q.retarget e).lieMap X = GenericLie.map R e.hom (Q.lieMap X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change _ = (_ ≫ Q.genericIso.hom.hom.hom) ≫ e.hom.hom.hom
  rw [Category.assoc]
  rfl

/-- The Lie lattice of a retargeted model is the image of the original lattice under the
differential of the retargeting isomorphism. -/
theorem lieLattice_retarget :
    (Q.retarget e).lieLattice = Q.lieLattice.map (GenericLie.map R e.hom) := by
  ext Y
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨Q.lieMap X, ⟨X, rfl⟩, (Q.retarget_lieMap e X).symm⟩
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨X, Q.retarget_lieMap e X⟩

end Retarget

section Comparison

variable {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]

/-- Two smooth models with the same integral points have the same Lie lattice, over a base on
which homomorphisms of generic fibres preserving integral points extend. -/
theorem lieLattice_eq_of_integralPoints_eq (hext : HasSmoothHomExtension (R := R) (L := L))
    {M N : IntegralModel R L H} (hM : M.IsSmooth) (hN : N.IsSmooth)
    (h : M.integralPoints = N.integralPoints) : M.lieLattice = N.lieLattice := by
  have hid : ∀ (P : IntegralModel R L H) (g : rationalPoints H),
      rationalPoints.map (𝟙 H) g = g := fun _ g => by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨φ⟩ := hext H H (𝟙 H) M N hM (fun g hg => by rw [hid M g, ← h]; exact hg)
  obtain ⟨ψ⟩ := hext H H (𝟙 H) N M hN (fun g hg => by rw [hid N g, h]; exact hg)
  have hle : ∀ {P Q : IntegralModel R L H} (χ : P.Hom Q (𝟙 H)),
      P.lieLattice ≤ Q.lieLattice := fun {P Q} χ X hX => by
    have h' := χ.map_lieLattice_le (Submodule.mem_map_of_mem (f := GenericLie.map R (𝟙 H)) hX)
    rwa [GenericLie.map_id] at h'
  exact le_antisymm (hle φ) (hle ψ)

end Comparison

section MatrixLie

/-- The polynomial vector group is affine over its base. -/
theorem vectorGroup_isAffineHom (A : CommRingCat.{u}) (n : ℕ) :
    IsAffineHom (VectorGroup.groupScheme A n).X.hom := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))))
  infer_instance

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (n : ℕ)

local instance vectorGroupGenericAffine :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) n).X.hom :=
  vectorGroup_isAffineHom _ n

local instance vectorGroupIntegralAffine :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of R) n).X.hom :=
  vectorGroup_isAffineHom _ n

local instance vectorGroupBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap R K)).obj
      (VectorGroup.groupScheme (CommRingCat.of R) n)).X.hom := by
  change IsAffineHom (pullback.snd (VectorGroup.groupScheme (CommRingCat.of R) n).X.hom
    (algebraBaseMap R K))
  infer_instance

/-- The epsilon coefficients of an integral tangent point of the polynomial vector group. -/
def integralVectorLieCoordinates
    (X : Additive (lieKernel (VectorGroup.groupScheme (CommRingCat.of R) n) R)) : Fin n → R :=
  fun j => ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom
    ((VectorGroup.coordinates (CommRingCat.of R) n _ X.toMul.val).toAdd j)).snd

omit [IsDomain R] [IsFractionRing R K] in
/-- Coordinates of affine points of the base-changed vector group: transporting along the
canonical isomorphism with the vector group over `K` keeps the coordinates of the underlying
point of the original vector group. -/
theorem coordinates_baseChangeIso_affinePoint (C : Type u) [CommRing C] [Algebra R C]
    [Algebra K C] [IsScalarTower R K C]
    (x : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap R K)).obj
      (VectorGroup.groupScheme (CommRingCat.of R) n)) C) :
    (VectorGroup.coordinates (CommRingCat.of K) n _
        (x ≫ (VectorGroup.baseChangeIso (CommRingCat.ofHom (algebraMap R K))).hom.hom.hom)).toAdd =
      (VectorGroup.coordinates (CommRingCat.of R) n _
        (Lie.affineBaseChangeEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n) C x)).toAdd := by
  rw [VectorGroup.coordinates_baseChangeIso_hom]
  rfl

variable {R K n} in
/-- The underlying dual-number point of the generic image of an integral tangent point of a
matrix vector model. -/
theorem matrixVector_lieMap_val (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : (matrixVector R K n B).LieModule) :
    ((matrixVector R K n B).lieMap X).toMul.val =
      (((Lie.kernelBaseChangeLinearEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n) K).symm
          (lieKernelMapLinear (VectorGroup.groupScheme (CommRingCat.of R) n)
            (Algebra.ofId R K) X)).toMul.val ≫
        (VectorGroup.baseChangeIso (CommRingCat.ofHom (algebraMap R K))).hom.hom.hom) ≫
          (VectorGroup.matrixHom (R := CommRingCat.of K) (B : Matrix (Fin n) (Fin n) K)).hom.hom :=
  rfl

variable {R K n} in
/-- The coordinates of the generic image of an integral tangent point of a matrix vector model:
the coordinates over `K[ε]` of the original dual-number point, multiplied by the basis matrix. -/
theorem matrixVector_lieMap_coordinates (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : (matrixVector R K n B).LieModule) :
    (VectorGroup.coordinates (CommRingCat.of K) n _
        ((matrixVector R K n B).lieMap X).toMul.val).toAdd =
      (B : Matrix (Fin n) (Fin n) K).map
          (scalarMap ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K (DualNumber K))))) *ᵥ
        ((VectorGroup.coordinates (CommRingCat.of R) n _
          (lieKernelMapLinear (VectorGroup.groupScheme (CommRingCat.of R) n)
            (Algebra.ofId R K) X).toMul.val).toAdd :
          Fin n → Γ(((algSpec (CommRingCat.of K)).obj
            (Opposite.op (CommAlgCat.of K (DualNumber K)))).left, ⊤)) := by
  have hpt : Lie.affineBaseChangeEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n)
      (DualNumber K)
      ((Lie.kernelBaseChangeLinearEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n) K).symm
        (lieKernelMapLinear (VectorGroup.groupScheme (CommRingCat.of R) n)
          (Algebra.ofId R K) X)).toMul.val =
      (lieKernelMapLinear (VectorGroup.groupScheme (CommRingCat.of R) n)
          (Algebra.ofId R K) X).toMul.val := by
    change (Lie.kernelBaseChangeLinearEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n) K
      ((Lie.kernelBaseChangeLinearEquiv R K (VectorGroup.groupScheme (CommRingCat.of R) n) K).symm
        _)).toMul.val = _
    rw [LinearEquiv.apply_symm_apply]
  rw [matrixVector_lieMap_val, VectorGroup.coordinates_matrixHom,
    coordinates_baseChangeIso_affinePoint R K n (DualNumber K), hpt]

omit [IsDomain R] [IsFractionRing R K] in
/-- The structure map of the affine `K`-test `Spec C` is the algebra map. -/
theorem ΓSpecIso_hom_scalarMap_algSpec (C : Type u) [CommRing C] [Algebra K C] (c : K) :
    (Scheme.ΓSpecIso (CommRingCat.of C)).hom
        (scalarMap ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K C))) c) =
      algebraMap K C c := by
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K C))).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of C)).hom) c = _
  rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

omit [IsDomain R] [IsFractionRing R K] in
/-- Coordinates of affine points of the polynomial vector group over `R` are natural in the
coefficient algebra. -/
theorem coordinates_affineMap {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B)
    (v : Lie.AffinePoints (VectorGroup.groupScheme (CommRingCat.of R) n) A) (j : Fin n) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom
        ((VectorGroup.coordinates (CommRingCat.of R) n _
          (Lie.affineMap (VectorGroup.groupScheme (CommRingCat.of R) n) f v)).toAdd j) =
      f ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((VectorGroup.coordinates (CommRingCat.of R) n _ v).toAdd j)) := by
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
    ((VectorGroup.coordinates (CommRingCat.of R) n _
      (((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op) ≫ v)).toAdd j) = _
  rw [VectorGroup.coordinates_comp]
  exact congrArg (fun q => q.hom
    ((VectorGroup.coordinates (CommRingCat.of R) n
      ((algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A))) v).toAdd j))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))

variable {R K n} in
/-- **The Lie lattice of a matrix vector model, in coordinates.** The standard Lie coordinates of
the generic image of an integral tangent point are its integral epsilon coordinates multiplied
by the basis matrix. -/
theorem matrixVector_lieMap_vectorLieCoordinates (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (X : (matrixVector R K n B).LieModule) :
    RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) n)
        VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)
        ((matrixVector R K n B).lieMap X) =
      (B : Matrix (Fin n) (Fin n) K) *ᵥ (algebraMap R K ∘ integralVectorLieCoordinates R n X) := by
  funext j
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom
    ((VectorGroup.coordinates (CommRingCat.of K) n _
      ((matrixVector R K n B).lieMap X).toMul.val).toAdd j)).snd = _
  rw [matrixVector_lieMap_coordinates]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hsum : ∀ (t : Finset (Fin n)) (z : Fin n → Γ(((algSpec (CommRingCat.of K)).obj
      (Opposite.op (CommAlgCat.of K (DualNumber K)))).left, ⊤)),
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom (∑ i ∈ t, z i) =
        ∑ i ∈ t, (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom (z i) :=
    fun t z => map_sum (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom.hom z t
  rw [hsum]
  simp only [map_mul, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := coordinates_affineMap R n
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R K))
    X.toMul.val i
  erw [ΓSpecIso_hom_scalarMap_algSpec K (DualNumber K) ((B : Matrix (Fin n) (Fin n) K) j i), hc]
  rw [Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_mul]
  simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.snd_one, smul_eq_mul, mul_one, mul_zero, smul_zero, add_zero]
  rfl

omit [IsDomain R] in
/-- Every coordinate vector over `R` is the epsilon coordinate vector of an integral tangent point
of the polynomial vector group. -/
theorem exists_integralVectorLieCoordinates (a : Fin n → R) :
    ∃ X : Additive (lieKernel (VectorGroup.groupScheme (CommRingCat.of R) n) R),
      integralVectorLieCoordinates R n X = a := by
  let T := (algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R (DualNumber R)))
  let p : T ⟶ (VectorGroup.groupScheme (CommRingCat.of R) n).X :=
    (VectorGroup.coordinates (CommRingCat.of R) n T).symm (Multiplicative.ofAdd fun j =>
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv (TrivSqZeroExt.inr (a j)))
  have hp : ∀ j, (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom
      ((VectorGroup.coordinates (CommRingCat.of R) n T p).toAdd j) = TrivSqZeroExt.inr (a j) := by
    intro j
    simp only [p, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv_hom_id_apply _
  have hker : Lie.reduction (VectorGroup.groupScheme (CommRingCat.of R) n) p = 1 := by
    apply (VectorGroup.coordinates (CommRingCat.of R) n _).injective
    apply Multiplicative.toAdd.injective
    funext j
    apply (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom _ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom _
    rw [Lie.reduction, coordinates_affineMap, hp, map_one, toAdd_one]
    simp
  refine ⟨Additive.ofMul ⟨p, hker⟩, funext fun j => ?_⟩
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom
    ((VectorGroup.coordinates (CommRingCat.of R) n T p).toAdd j)).snd = a j
  rw [hp]
  rfl

variable {R K n} in
/-- **The Lie lattice of a matrix vector model**: a tangent vector of the generic vector group
lies in it exactly when its standard Lie coordinates lie in the lattice spanned over `R` by the
columns of the basis matrix. -/
theorem matrixVector_mem_lieLattice_iff (B : (Matrix (Fin n) (Fin n) K)ˣ)
    (Y : GenericLie R (VectorGroup.groupScheme (CommRingCat.of K) n)) :
    Y ∈ (matrixVector R K n B).lieLattice ↔
      ∃ a : Fin n → R,
        RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) n)
          VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K) Y =
        (B : Matrix (Fin n) (Fin n) K) *ᵥ (algebraMap R K ∘ a) := by
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨_, matrixVector_lieMap_vectorLieCoordinates B X⟩
  · rintro ⟨a, ha⟩
    obtain ⟨X, hX⟩ := exists_integralVectorLieCoordinates R n a
    refine ⟨X, ?_⟩
    apply (RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) n)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K)).injective
    rw [ha, ← hX]
    exact matrixVector_lieMap_vectorLieCoordinates B X

end MatrixLie

end Langlands.GroupScheme.IntegralModel
