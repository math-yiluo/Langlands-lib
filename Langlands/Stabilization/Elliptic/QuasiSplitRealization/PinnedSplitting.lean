import Langlands.GroupScheme.Rational.OperatorHighestSpaces
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.OuterAction
import Langlands.GroupScheme.Reductive.PinnedAutomorphismLift
import Langlands.GroupScheme.Reductive.GaloisPinningIso
import Langlands.GroupScheme.MatrixRepresentation.CoordinateLineWeightPositivity
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.MatrixRepresentation.NormalCharacterSpan
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicity.TangentStability
import Langlands.GroupScheme.Rational.HighestWeightIntertwiners

/-! # Homomorphic choice of implementing matrices for pinned automorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.Endoscopy.Parameter
open Langlands.GroupScheme.MatrixRepresentation (OperatorModule OperatorAlgebra)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
  {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

omit [IsAffineHom G.X.hom] in
/-- Conjugating a representation by a rational point of `GL` is intertwined by the matrix of
that point. -/
theorem intertwines_conjugate
    (g : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)).X) :
    MatrixRepresentation.Intertwines ρ (ρ.conjugate g)
      ((MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix g :
        Matrix (Fin n) (Fin n) ℂ) := by
  intro A x
  rw [MatrixRepresentation.conjugate_affineMatrix, MatrixRepresentation.affineMatrix_constantPoint]
  let U := Matrix.GeneralLinearGroup.map (algebraMap ℂ A)
    ((MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix g)
  change (U : Matrix (Fin n) (Fin n) A) * _ =
    ((U * ρ.affineMatrix A x * U⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) * U
  rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

omit [IsAffineHom G.X.hom] in
/-- The rational matrix of a representation is the standard rational matrix of the image
point. -/
theorem standard_rationalMatrix_comp {H : GroupScheme (Spec (CommRingCat.of ℂ))}
    (τ : MatrixRepresentation H (Fin n)) (y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ H.X) :
    (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix
      (y ≫ τ.hom.hom) = τ.rationalMatrix y := by
  rw [← MatrixRepresentation.rationalMatrix_restrict]
  rw [show (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).restrict τ = τ from
    Category.comp_id τ]

section Reduced

variable [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- On a reduced group, a matrix implementing an automorphism on the rational points
identifies the restricted representation with the conjugated one. -/
theorem restrict_eq_conjugate {x : ComplexGL n} {σ : CategoryTheory.Aut G}
    (h : Implements ρ x σ) :
    ρ.restrict σ.asIso.hom =
      ρ.conjugate (GeneralLinear.CocharacterDiagonal.rationalMatrixPoint x) := by
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  have : Mono (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).hom.hom := by
    change Mono (𝟙 (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)).X)
    infer_instance
  apply (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix_injective
  rw [standard_rationalMatrix_comp, standard_rationalMatrix_comp,
    MatrixRepresentation.conjugate_rationalMatrix,
    MatrixRepresentation.standard_rationalMatrix_rationalMatrixPoint,
    MatrixRepresentation.rationalMatrix_restrict]
  exact h y

omit [IsAffineHom G.X.hom] in
/-- On a reduced group, a matrix implementing an automorphism on the rational points
intertwines the representation with its restriction along the automorphism. -/
theorem Implements.intertwines {x : ComplexGL n} {σ : CategoryTheory.Aut G}
    (h : Implements ρ x σ) :
    MatrixRepresentation.Intertwines ρ (ρ.restrict σ.asIso.hom)
      (x : Matrix (Fin n) (Fin n) ℂ) := by
  have hc := intertwines_conjugate ρ (GeneralLinear.CocharacterDiagonal.rationalMatrixPoint x)
  rwa [MatrixRepresentation.standard_rationalMatrix_rationalMatrixPoint,
    ← restrict_eq_conjugate ρ h] at hc

end Reduced

omit [IsAffineHom G.X.hom] in
/-- The identity matrix implements the identity automorphism. -/
theorem implements_one : Implements ρ 1 1 := by
  intro y
  change ρ.rationalMatrix (y ≫ (𝟙 G : G ⟶ G).hom.hom) = 1 * ρ.rationalMatrix y * 1⁻¹
  simp

omit [IsAffineHom G.X.hom] in
/-- The inverse of a matrix implementing `σ` implements `σ⁻¹`. -/
theorem implements_inv {x : ComplexGL n} {σ : CategoryTheory.Aut G} (h : Implements ρ x σ) :
    Implements ρ x⁻¹ σ⁻¹ := by
  intro y
  have hy : (y ≫ σ⁻¹.asIso.hom.hom.hom) ≫ σ.asIso.hom.hom.hom = y := by
    rw [Category.assoc, ← Grp.comp_hom_hom]
    change y ≫ (σ * σ⁻¹).asIso.hom.hom.hom = y
    rw [mul_inv_cancel]
    change y ≫ (𝟙 G : G ⟶ G).hom.hom = y
    simp
  have hx := h (y ≫ σ⁻¹.asIso.hom.hom.hom)
  rw [hy] at hx
  rw [hx]
  group

/-- The based root-datum automorphisms whose pinned lift is implemented by a matrix. -/
def implementedAut (p : SplitPinning G) : Subgroup p.basedRootDatumAut where
  carrier := {e | ∃ x : ComplexGL n, Implements ρ x (p.basedRootDatumAutLift e)}
  one_mem' := ⟨1, by rw [map_one]; exact implements_one ρ⟩
  mul_mem' := by
    rintro e f ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [map_mul]; exact implements_mul ρ hx hy⟩
  inv_mem' := by
    rintro e ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [map_inv]; exact implements_inv ρ hx⟩

/-- Matrices acting on the operator module of `ρ`. -/
def operatorEndEquiv : Matrix (Fin n) (Fin n) ℂ ≃* Module.End ℂ (OperatorModule ρ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).toMulEquiv

/-- Invertible matrices acting on the operator module of `ρ`. -/
def operatorGL : ComplexGL n →* Module.End ℂ (OperatorModule ρ) :=
  (operatorEndEquiv ρ).toMonoidHom.comp (Units.coeHom _)

/-- The based automorphisms act on the character lattice through their weight maps. -/
instance (p : SplitPinning G) : MulAction (implementedAut ρ p) (characterLattice p.torus) :=
  MulAction.compHom _ ((RootPairing.Equiv.weightHom p.rootDatum).comp
    (p.basedRootDatumAut.subtype.comp (implementedAut ρ p).subtype))

theorem implementedAut_smul_def (p : SplitPinning G) (e : implementedAut ρ p)
    (lam : characterLattice p.torus) : e • lam = e.val.val.weightEquiv lam :=
  rfl

omit [IsAffineHom G.X.hom] in
theorem operatorGL_toModule (x : ComplexGL n) (v : Fin n → ℂ) :
    operatorGL ρ x (MatrixRepresentation.toModule ρ v) =
      MatrixRepresentation.toModule ρ ((x : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) :=
  rfl

omit [IsAffineHom G.X.hom] in
theorem operatorGL_injective : Function.Injective (operatorGL ρ) := fun _ _ h =>
  Units.ext ((operatorEndEquiv ρ).injective h)

omit [IsAffineHom G.X.hom] in
theorem exists_operatorGL_eq (g : Module.End ℂ (OperatorModule ρ)) (hg : IsUnit g) :
    ∃ x : ComplexGL n, operatorGL ρ x = g := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨Units.map (operatorEndEquiv ρ).symm.toMonoidHom u, ?_⟩
  simp [operatorGL]

section Reduced

variable [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- On a reduced group, the matrices implementing the identity are exactly those acting on the
operator module by module endomorphisms. -/
theorem implements_one_iff (x : ComplexGL n) :
    Implements ρ x 1 ↔ ∃ g : OperatorModule ρ →ₗ[OperatorAlgebra G] OperatorModule ρ,
      operatorGL ρ x = g.restrictScalars ℂ := by
  constructor
  · intro h
    have hC := Implements.intertwines ρ h
    have hC' : MatrixRepresentation.Intertwines ρ ρ (x : Matrix (Fin n) (Fin n) ℂ) := by
      have he : ρ.restrict (1 : CategoryTheory.Aut G).asIso.hom = ρ :=
        MatrixRepresentation.restrict_id ρ
      rwa [he] at hC
    refine ⟨hC'.toModuleMap, LinearMap.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := (MatrixRepresentation.toModule ρ).surjective v
    rw [operatorGL_toModule, LinearMap.restrictScalars_apply,
      MatrixRepresentation.Intertwines.toModuleMap_toModule]
  · rintro ⟨g, hg⟩ y
    have hC := MatrixRepresentation.intertwines_toMatrix' g
    have hmap : MatrixRepresentation.coordinateMap g = (x : Matrix (Fin n) (Fin n) ℂ).mulVecLin := by
      refine LinearMap.ext fun v => ?_
      apply (MatrixRepresentation.toModule ρ).injective
      rw [MatrixRepresentation.toModule_coordinateMap, Matrix.mulVecLin_apply,
        ← operatorGL_toModule, hg, LinearMap.restrictScalars_apply]
    rw [hmap, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at hC
    have hr := hC.rationalMatrix y
    change ρ.rationalMatrix (y ≫ (𝟙 G : G ⟶ G).hom.hom) = x * ρ.rationalMatrix y * x⁻¹
    rw [Grp.id_hom_hom, Category.comp_id]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hr, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]

open Langlands.Algebra.HighestSpaceSplitting in
/-- A matrix implementing the pinned lift of a based automorphism `e` carries the highest
space of weight `lam` in the operator module into the highest space of weight `e lam`. -/
theorem mem_highestSpace_of_implements (p : SplitPinning G) (e : p.basedRootDatumAut)
    {x : ComplexGL n} (h : Implements ρ x (p.basedRootDatumAutLift e))
    {lam : characterLattice p.torus} {v : OperatorModule ρ}
    (hv : v ∈ highestSpace (OperatorAlgebra G) (p.moduleWeightSpace ρ) p.weightLE lam) :
    operatorGL ρ x v ∈
      highestSpace (OperatorAlgebra G) (p.moduleWeightSpace ρ) p.weightLE
        (e.val.weightEquiv lam) := by
  have hσ : ∀ a b, p.weightLE a b → p.weightLE (e.val.weightEquiv a) (e.val.weightEquiv b) := by
    intro a b hab
    change e.val.weightEquiv b - e.val.weightEquiv a ∈ p.positiveRootMonoid
    have hs : e.val.weightEquiv (b - a) = e.val.weightEquiv b - e.val.weightEquiv a :=
      e.val.weightEquiv.toLinearMap.map_sub b a
    rw [← hs]
    exact (SplitPinning.weightMap_mem_positiveRootMonoid_iff e.val e.property (b - a)).mpr hab
  have hx : ∀ c, ∀ w ∈ p.moduleWeightSpace ρ c,
      operatorGL ρ x w ∈ p.moduleWeightSpace ρ (e.val.weightEquiv c) := by
    intro c w hw
    obtain ⟨w, rfl⟩ := (MatrixRepresentation.toModule ρ).surjective w
    rw [SplitPinning.toModule_mem_moduleWeightSpace] at hw
    rw [operatorGL_toModule, SplitPinning.toModule_mem_moduleWeightSpace]
    have he : ∀ χ, e.val.weightMap χ =
        characterLattice.congr (p.basedRootDatumAutTorusLift e).asIso χ := fun χ =>
      (LinearEquiv.congr_fun (p.basedRootDatumAutTorusLift_character e) χ).symm
    have h1 := SplitPinning.mulVec_mem_representationWeightSpace (p := p)
      (Implements.intertwines ρ h) hw
    rwa [SplitPinning.representationWeightSpace_restrict_iso_weightMap
      (p.basedRootDatumAutLift e).asIso (p.basedRootDatumAutTorusLift e).asIso
      (p.basedRootDatumAutLift_square e) e.val he ρ c] at h1
  have hsub : ∀ N : Submodule (OperatorAlgebra G) (OperatorModule ρ),
      ∃ N' : Submodule (OperatorAlgebra G) (OperatorModule ρ),
        N'.restrictScalars ℂ = (N.restrictScalars ℂ).map (operatorGL ρ x) := by
    intro N
    have hV := MatrixRepresentation.isStableSubspace_coordinateSubspace N
    have hV' : ρ.IsStableSubspace ((MatrixRepresentation.coordinateSubspace N).map
        (x : Matrix (Fin n) (Fin n) ℂ).mulVecLin) := by
      apply MatrixRepresentation.isStableSubspace_of_rationalMatrix
      rintro g _ ⟨w, hw, rfl⟩
      refine ⟨(ρ.rationalMatrix (g ≫ (p.basedRootDatumAutLift e)⁻¹.asIso.hom.hom.hom) :
        Matrix (Fin n) (Fin n) ℂ) *ᵥ w, hV.rationalMatrix_mulVec_mem _ hw, ?_⟩
      have hi := implements_inv ρ h g
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [hi, ← Units.val_mul, ← Units.val_mul]
      congr 2
      group
    refine ⟨hV'.toSubmodule, ?_⟩
    ext v
    obtain ⟨v, rfl⟩ := (MatrixRepresentation.toModule ρ).surjective v
    rw [Submodule.restrictScalars_mem, MatrixRepresentation.IsStableSubspace.toModule_mem_toSubmodule]
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact ⟨MatrixRepresentation.toModule ρ w, hw, by
        rw [operatorGL_toModule]; exact congrArg _ hwv⟩
    · rintro ⟨u, hu, huv⟩
      obtain ⟨w, rfl⟩ := (MatrixRepresentation.toModule ρ).surjective u
      rw [operatorGL_toModule] at huv
      exact ⟨w, hu, (MatrixRepresentation.toModule ρ).injective huv⟩
  exact mapsTo_highestSpace_of_map (R := OperatorAlgebra G) hσ (operatorGL ρ x) hx hsub hv

open Langlands.Algebra.HighestSpaceSplitting in
/-- For a semisimple representation of a reduced pinned group, the matrices implementing the
pinned lifts of the based automorphisms can be chosen multiplicatively. -/
theorem exists_implementedAut_section (p : SplitPinning G) (hss : ρ.IsSemisimple) :
    ∃ s : implementedAut ρ p →* ComplexGL n,
      ∀ e, Implements ρ (s e) (p.basedRootDatumAutLift e.val) := by
  let Imp : implementedAut ρ p → Set (ComplexGL n) :=
    fun e => {x | Implements ρ x (p.basedRootDatumAutLift e.val)}
  have hne : ∀ e, (Imp e).Nonempty := fun e => e.property
  have hmul : ∀ e f x y, x ∈ Imp e → y ∈ Imp f → x * y ∈ Imp (e * f) := by
    intro e f x y hx hy
    change Implements ρ (x * y) (p.basedRootDatumAutLift (e * f).val)
    rw [Subgroup.coe_mul, map_mul]
    exact implements_mul ρ hx hy
  have hinv : ∀ e x, x ∈ Imp e → x⁻¹ ∈ Imp e⁻¹ := by
    intro e x hx
    change Implements ρ x⁻¹ (p.basedRootDatumAutLift (e⁻¹).val)
    rw [Subgroup.coe_inv, map_inv]
    exact implements_inv ρ hx
  have hone : ∀ x, x ∈ Imp 1 ↔ ∃ g : OperatorModule ρ →ₗ[OperatorAlgebra G] OperatorModule ρ,
      operatorGL ρ x = g.restrictScalars ℂ := by
    intro x
    change Implements ρ x (p.basedRootDatumAutLift (1 : implementedAut ρ p).val) ↔ _
    rw [OneMemClass.coe_one, map_one]
    exact implements_one_iff ρ x
  have hW : ∀ (e : implementedAut ρ p) x, x ∈ Imp e → ∀ lam, ∀ v ∈ highestSpace
      (OperatorAlgebra G) (p.moduleWeightSpace ρ) p.weightLE lam,
      operatorGL ρ x v ∈ highestSpace (OperatorAlgebra G) (p.moduleWeightSpace ρ) p.weightLE
        (e • lam) :=
    fun e _ hx _ _ hv => mem_highestSpace_of_implements ρ p e.val hx hv
  exact (p.isHighestWeightModule ρ hss).exists_monoidHom (operatorGL ρ) (operatorGL_injective ρ)
    Imp hne hmul hinv hone (exists_operatorGL_eq ρ) hW

end Reduced

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
