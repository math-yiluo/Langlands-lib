import Langlands.Endoscopy.Classical.UnitaryRationalMatrices
import Langlands.GroupScheme.Examples.SignedUnitarySplitting
import Langlands.GroupScheme.Examples.QuasiSplitUnitarySplitTorus
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.Torus.Lattice

/-! # Diagonal split torus and self-dual weights for signed unitary groups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Algebra
open scoped TensorProduct CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.SignedUnitary
open Endoscopy.SplitBC (Family Index size row two_mul_le_size)
open Endoscopy.SelfDualBlocks (IsSelfDual)
open QuasiSplitUnitary (scalarConjugation tensorCoefficientMap tensorCoefficientMap_algebraMap)

variable {b : Family} {n : ℕ}

/-- Split diagonal coordinates with reciprocal reversed half. -/
def entries {A : Type*} [CommGroup A] (t : ULift.{u} (Fin n) → A) (i : Index b n) : A :=
  if h : i.val < n then t ⟨⟨i.val, h⟩⟩ else
  if h : i.rev.val < n then (t ⟨⟨i.rev.val, h⟩⟩)⁻¹ else 1

@[simp] theorem entries_row {A : Type*} [CommGroup A] (t : ULift.{u} (Fin n) → A)
    (j : Fin n) : entries t (row b j) = t ⟨j⟩ := by
  simp [entries, row]

theorem entries_rev {A : Type*} [CommGroup A] (t : ULift.{u} (Fin n) → A) (i : Index b n) :
    entries t i.rev = (entries t i)⁻¹ := by
  have hs := two_mul_le_size b n
  have hr := Fin.val_rev i
  simp only [entries, Fin.rev_rev]
  split_ifs <;> first | omega | simp

theorem entries_map {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B)
    (t : ULift.{u} (Fin n) → A) (i : Index b n) :
    entries (f ∘ t) i = f (entries t i) := by
  simp only [entries]
  split_ifs <;> simp

/-- A self-dual integer function is determined by its first half. -/
theorem entries_zpow {A : Type*} [CommGroup A] {m : Index b n → ℤ} (hm : IsSelfDual m)
    (a : A) (i : Index b n) :
    entries (fun j : ULift.{u} (Fin n) => a ^ m (row b j.down)) i = a ^ m i := by
  unfold entries
  split
  · rfl
  split
  · change (a ^ m i.rev)⁻¹ = _
    rw [hm, zpow_neg, inv_inv]
  · have h : i.rev = i := by
      apply Fin.ext
      have hr := Fin.val_rev i
      cases b <;> simp only [size] at * <;> omega
    have hi := hm i
    rw [h] at hi
    rw [show m i = 0 by omega, zpow_zero]

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsQuadraticExtension F E]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Matrices
variable (R : Type u) [CommRing R] [Algebra F R] (b : Family) (n : ℕ)

def entriesHom (A : Type*) [CommGroup A] : (ULift.{u} (Fin n) → A) →* (Index b n → A) where
  toFun := entries
  map_one' := by ext i; simp only [entries]; split_ifs <;> simp
  map_mul' t s := by ext i; simp only [entries, Pi.mul_apply]; split_ifs <;> simp [mul_comm]

def unitaryDiagonal (c : E ≃ₐ[F] E) : (ULift.{u} (Fin n) → Rˣ) →* matrixPoints R (size b n) c :=
  let f := (Units.map (algebraMap R (E ⊗[F] R)).toMonoidHom)
  let tmap : (ULift.{u} (Fin n) → Rˣ) →* (Index b n → (E ⊗[F] R)ˣ) :=
    { toFun := fun t i => f (entries t i)
      map_one' := by
        change (fun i => f (entriesHom b n Rˣ 1 i)) = _
        simp
        rfl
      map_mul' := by
        intro s t
        change (fun i => f (entriesHom b n Rˣ (s*t) i)) =
          (fun i => f (entriesHom b n Rˣ s i)) * (fun i => f (entriesHom b n Rˣ t i))
        ext i
        simp }
  ((GeneralLinear.familyDiagonal _).comp tmap).codRestrict _ (by
    intro t
    rw [matrixPoints, Shimura.AlgebraInvolution.mem_unitary_iff]
    let a := fun i : Index b n => algebraMap R (E ⊗[F] R) ((entries t i : Rˣ) : R)
    change Matrix.diagonal a * adjoint (scalarConjugation R c) (Matrix.diagonal a) = 1
    ext i j
    rw [Matrix.diagonal_mul, adjoint, Matrix.of_apply]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← mul_pow, neg_mul_neg, one_mul,
        one_pow, one_mul]
      simp only [a, AlgEquiv.commutes, entries_rev]
      rw [← map_mul, Units.mul_inv, map_one]
    · have h' : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e.symm)
      rw [Matrix.diagonal_apply_ne _ h', map_zero, mul_zero, mul_zero, Matrix.one_apply_ne h])

@[simp] theorem unitaryDiagonal_val (c : E ≃ₐ[F] E) (t : ULift.{u} (Fin n) → Rˣ) :
    (unitaryDiagonal R b n c t).val.val =
      Matrix.diagonal (fun i => algebraMap R (E ⊗[F] R) ((entries t i : Rˣ) : R)) := rfl

end Matrices

variable {κ : Type u} [Fintype κ] (v : Module.Basis κ F (Matrix (Index b n) (Index b n) E))
  (c : E ≃ₐ[F] E)
local notation "A" => CommRingCat.of F
local notation "S" => Spec A
local notation "I" => ULift (Fin n)
local notation "𝕋" => splitTorus.commGroupScheme S I
local notation "𝔾" => groupScheme v c

def torusPoints (T : Over S) : (T ⟶ (𝕋).X) →* (T ⟶ (𝔾).X) :=
  (pointsEquiv v c T).symm.toMonoidHom.comp
    ((unitaryDiagonal ((algΓ A).obj T).unop b n c).comp (splitTorus.pointsEquiv I T).toMonoidHom)

@[simp] theorem torusPoints_apply (T : Over S) (t : T ⟶ (𝕋).X) :
    pointsEquiv v c T (torusPoints v c T t) =
      unitaryDiagonal ((algΓ A).obj T).unop b n c (splitTorus.pointsEquiv I T t) :=
  MulEquiv.apply_symm_apply _ _

theorem torusPoints_naturality {T T' : Over S} (a : T' ⟶ T) (t : T ⟶ (𝕋).X) :
    torusPoints v c T' (a ≫ t) = a ≫ torusPoints v c T t := by
  apply (pointsEquiv v c T').injective
  apply Subtype.ext
  apply Units.ext
  rw [pointsEquiv_naturality, torusPoints_apply, torusPoints_apply,
    splitTorus.pointsEquiv_naturality]
  erw [unitaryDiagonal_val, unitaryDiagonal_val]
  ext i j
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split
  · let f := ((algΓ A).map a).unop.hom
    change algebraMap _ _ (entries ((Units.map f.toMonoidHom) ∘ splitTorus.pointsEquiv I T t) i).val = _
    erw [entries_map]
    rfl
  · exact (map_zero _).symm

/-- The split torus of the signed unitary group in the standard coordinates. -/
def diagonalTorus : (𝕋).toGrp ⟶ 𝔾 := homOfPoints (torusPoints v c) (torusPoints_naturality v c)

theorem torus_matrix (T : Over S) (t : T ⟶ (𝕋).X) :
    (matrixCoordinates v c T (t ≫ (diagonalTorus v c).hom.hom)).val =
      Matrix.diagonal (fun i => algebraMap ((algΓ A).obj T).unop
        (E ⊗[F] ((algΓ A).obj T).unop) (entries (splitTorus.pointsEquiv I T t) i).val) := by
  rw [diagonalTorus, comp_homOfPoints]
  exact congrArg (fun g => g.val.val) (torusPoints_apply v c T t)

instance mono_diagonalTorus : Mono (diagonalTorus v c).hom.hom where
  right_cancellation {T} x y h := by
    apply (splitTorus.pointsEquiv I T).injective
    funext j
    apply Units.ext
    have e := congrArg (fun z => (matrixCoordinates v c T z).val) h
    change (matrixCoordinates v c T _).val = (matrixCoordinates v c T _).val at e
    rw [torus_matrix, torus_matrix] at e
    have er := congrArg (fun M : Matrix (Index b n) (Index b n) _ => M (row b j.down) (row b j.down)) e
    simp only [Matrix.diagonal_apply_eq, entries_row] at er
    exact Algebra.TensorProduct.includeRight_injective (B := ((algΓ A).obj T).unop)
      (algebraMap F E).injective er

theorem isSplitSubtorus_diagonalTorus (hc : c ≠ AlgEquiv.refl) :
    IsSplitSubtorus (diagonalTorus v c) := by
  have := (isConnectedReductive v c hc).smooth
  have := (isConnectedReductive v c hc).isAffineHom
  have ht : IsSplitTorus (𝕋).toGrp := isSplitTorus_splitTorus _
  have : IsAffineHom (𝕋).X.hom := ht.isAffineHom
  exact ⟨ht, ht.isTorus.isClosedSubgroup_of_mono _⟩

variable (F) in
def weight (m : Index b n → ℤ) : cocharacterLattice 𝕋 :=
  (splitTorus.cocharacterLatticeEquiv F I).symm (fun j => m (row b j.down))

def diagonalCocharacter (m : Index b n → ℤ) : (Gm S).toGrp ⟶ 𝔾 :=
  CommGroupScheme.groupHom (weight F m) ≫ diagonalTorus v c

theorem cocharacter_matrix {m : Index b n → ℤ} (hm : IsSelfDual m)
    (T : Over S) (t : T ⟶ (Gm S).X) :
    (matrixCoordinates v c T (t ≫ (diagonalCocharacter v c m).hom.hom)).val =
      Matrix.diagonal (fun i => algebraMap ((algΓ A).obj T).unop
        (E ⊗[F] ((algΓ A).obj T).unop) (Gm.pointsEquiv S T t ^ m i).val) := by
  change (matrixCoordinates v c T (t ≫ (CommGroupScheme.groupHom (weight F m)).hom.hom ≫
    (diagonalTorus v c).hom.hom)).val = _
  rw [← Category.assoc, torus_matrix, weight, splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
  simp only [entries_zpow hm]

theorem rationalMatrixCoordinates_cocharacter {m : Index b n → ℤ} (hm : IsSelfDual m)
    (t : rationalPoints (Gm S).toGrp) :
    rationalMatrixCoordinates v c (rationalPoints.map (diagonalCocharacter v c m) t) =
      Matrix.diagonal (fun i => algebraMap F E ((Gm.affinePointsEquiv (𝟙 S) t ^ m i).val)) := by
  let T := Over.mk (𝟙 S)
  let R := ((algΓ A).obj T).unop
  have he (r : R) : WeilGm.sectionTensorEquiv A E (algebraMap R (E ⊗[F] R) r) =
      algebraMap F E ((Scheme.ΓSpecIso A).hom r) := by
    change WeilGm.sectionTensorEquiv A E ((1 : E) ⊗ₜ[A] r) = _
    rw [WeilGm.sectionTensorEquiv_tmul]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  ext i j
  rw [rationalMatrixCoordinates_apply, rationalPoints.map_apply]
  change WeilGm.sectionTensorEquiv A E
    ((matrixCoordinates v c T (t ≫ (diagonalCocharacter v c m).hom.hom)).val i j) = _
  rw [cocharacter_matrix v c hm]
  simp only [Matrix.diagonal_apply]
  split
  · refine (he _).trans ?_
    let f := Units.map (Scheme.ΓSpecIso A).hom.hom.toMonoidHom
    change algebraMap F E (f (Gm.pointsEquiv S T t ^ m i)).val =
      algebraMap F E (f (Gm.pointsEquiv S T t) ^ m i).val
    rw [map_zpow]
  · exact map_zero _

end Langlands.GroupScheme.SignedUnitary
