import Langlands.Endoscopy.LieKernel.Change
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Endomorphisms of the Lie algebra commuting with the rational adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology Opposite
open CategoryTheory.CartesianMonoidalCategory GroupScheme.MatrixRepresentation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Matrix

universe u

set_option backward.isDefEq.respectTransparency false

namespace ChangeAdjoint

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : Lie.FiniteCoordinates G d)

/-- Finite Lie coordinates on the rational Lie algebra. -/
abbrev baseEquiv : Space G ≃ₗ[F] (Fin d → F) := c.equiv (.of (CommRingCat.of F) F)

/-- The matrix of an endomorphism of the rational Lie algebra in finite Lie coordinates. -/
def coordMatrix (τ : Space G →ₗ[F] Space G) : Matrix (Fin d) (Fin d) F :=
  LinearMap.toMatrix' ((baseEquiv c).toLinearMap ∘ₗ τ ∘ₗ (baseEquiv c).symm.toLinearMap)

theorem baseEquiv_apply (τ : Space G →ₗ[F] Space G) (x : Space G) :
    baseEquiv c (τ x) = coordMatrix c τ *ᵥ baseEquiv c x := by
  rw [coordMatrix, LinearMap.toMatrix'_mulVec]
  simp

/-- The constant morphism `G ⟶ 𝔸^d` with value `v`. -/
def constPoint (v : Fin d → F) : G.X ⟶ coefficientSpace (Fin d) (CommRingCat.of F) :=
  Over.mkIdTerminal.from G.X ≫ constantCoefficientPoint v

/-- The morphism `g ↦ ρ(g) (T v)` for the coordinate adjoint representation `ρ`. -/
def slicePoint (T : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    G.X ⟶ coefficientSpace (Fin d) (CommRingCat.of F) :=
  lift (𝟙 G.X) (constPoint v) ≫ Lie.sliceMap (Lie.adjointRepresentation c) T

/-- The morphism `g ↦ T (ρ(g) v)` for the coordinate adjoint representation `ρ`. -/
def linearSlicePoint (T : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    G.X ⟶ coefficientSpace (Fin d) (CommRingCat.of F) :=
  lift (𝟙 G.X) (constPoint v) ≫ Lie.sliceMap (Lie.adjointRepresentation c) 1 ≫
    Lie.linearPoint T

omit [IsAffineHom G.X.hom] in
theorem coordinates_constPoint (S : CommAlgCat.{u} (CommRingCat.of F))
    (g : (algSpec (CommRingCat.of F)).obj (op S) ⟶ G.X) (v : Fin d → F) :
    (fun j => (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        (coefficientCoordinates (g ≫ constPoint v) j)) =
      algebraMap (CommRingCat.of F) S ∘ v := by
  funext j
  rw [constPoint, ← Category.assoc, coefficientCoordinates_constant]
  exact Lie.ΓSpecIso_hom_scalarMap S (v j)

theorem coordinates_slicePoint (T : Matrix (Fin d) (Fin d) F)
    (S : CommAlgCat.{u} (CommRingCat.of F))
    (g : (algSpec (CommRingCat.of F)).obj (op S) ⟶ G.X) (v : Fin d → F) :
    (fun i => (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        (coefficientCoordinates (g ≫ slicePoint c T v) i)) =
      ((Lie.adjointRepresentation c).affineMatrix S g : Matrix (Fin d) (Fin d) S) *ᵥ
        (T.map (algebraMap (CommRingCat.of F) S) *ᵥ (algebraMap (CommRingCat.of F) S ∘ v)) := by
  rw [slicePoint, ← Category.assoc, comp_lift, Category.comp_id, Lie.affineCoordinates_sliceMap,
    coordinates_constPoint]

theorem coordinates_linearSlicePoint (T : Matrix (Fin d) (Fin d) F)
    (S : CommAlgCat.{u} (CommRingCat.of F))
    (g : (algSpec (CommRingCat.of F)).obj (op S) ⟶ G.X) (v : Fin d → F) :
    (fun i => (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        (coefficientCoordinates (g ≫ linearSlicePoint c T v) i)) =
      T.map (algebraMap (CommRingCat.of F) S) *ᵥ
        (((Lie.adjointRepresentation c).affineMatrix S g : Matrix (Fin d) (Fin d) S) *ᵥ
          (algebraMap (CommRingCat.of F) S ∘ v)) := by
  have h := Lie.affineCoordinates_sliceMap (Lie.adjointRepresentation c) 1 S g (g ≫ constPoint v)
  rw [coordinates_constPoint, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at h
  rw [linearSlicePoint, ← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id,
    Lie.coefficientCoordinates_linearPoint, ← h]
  funext i
  rw [RingHom.map_mulVec]
  congr 1
  ext a b
  exact Lie.ΓSpecIso_hom_scalarMap S (T a b)

omit [IsAffineHom G.X.hom] in
/-- Morphisms from an affine test into `𝔸^d` agree when their coordinates in the test
algebra agree. -/
theorem coefficient_ext {S : CommAlgCat.{u} (CommRingCat.of F)}
    {x y : (algSpec (CommRingCat.of F)).obj (op S) ⟶ coefficientSpace (Fin d) (CommRingCat.of F)}
    (h : (fun i => (Scheme.ΓSpecIso (CommRingCat.of S)).hom (coefficientCoordinates x i)) =
      fun i => (Scheme.ΓSpecIso (CommRingCat.of S)).hom (coefficientCoordinates y i)) :
    x = y := by
  apply coefficientCoordinates_injective
  funext i
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).hom).1
    (congrFun h i)

variable {c}

/-- The rational adjoint action in finite Lie coordinates is the coordinate adjoint
representation at the corresponding affine point. -/
theorem baseEquiv_smul (p : rationalPoints G) (y : Space G) :
    baseEquiv c (p • y) =
      ((Lie.adjointRepresentation c).affineMatrix (.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F G p) : Matrix (Fin d) (Fin d) F) *ᵥ baseEquiv c y := by
  rw [← affineAction_apply, Lie.adjointRepresentation_affineAction]
  rfl

/-- Commutation with the rational adjoint action, in finite Lie coordinates. -/
theorem affineMatrix_rational_comm {τ : Space G →ₗ[F] Space G}
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (p : rationalPoints G)
    (v : Fin d → F) :
    ((Lie.adjointRepresentation c).affineMatrix (.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F G p) : Matrix (Fin d) (Fin d) F) *ᵥ
        (coordMatrix c τ *ᵥ v) =
      coordMatrix c τ *ᵥ (((Lie.adjointRepresentation c).affineMatrix (.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F G p) : Matrix (Fin d) (Fin d) F) *ᵥ v) := by
  obtain ⟨x, rfl⟩ := (baseEquiv c).surjective v
  have h1 := baseEquiv_apply c τ (p • x)
  have h2 := baseEquiv_smul (c := c) p x
  have h3 := baseEquiv_smul (c := c) p (τ x)
  have h4 := baseEquiv_apply c τ x
  rw [← h4, ← h3, ← hτ, h1, h2]

/-- **Density.** Commutation with the rational adjoint action gives the identity of
morphisms `g ↦ ρ(g) (T v)` and `g ↦ T (ρ(g) v)` on the whole group scheme. -/
theorem slicePoint_eq [IsReduced G.X.left] (hD : HasDenseRationalPoints F G.X)
    {τ : Space G →ₗ[F] Space G} (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (v : Fin d → F) :
    slicePoint c (coordMatrix c τ) v = linearSlicePoint c (coordMatrix c τ) v := by
  refine hom_ext_of_denseRationalPoints hD fun p => ?_
  rw [← cancel_epi (ringTestSelfIso F).hom, ← Category.assoc, ← Category.assoc]
  change AffineWeil.sectionsCoeffEquiv F G p ≫ _ = AffineWeil.sectionsCoeffEquiv F G p ≫ _
  apply coefficient_ext
  rw [coordinates_slicePoint c _ (.of (CommRingCat.of F) F),
    coordinates_linearSlicePoint c _ (.of (CommRingCat.of F) F)]
  exact affineMatrix_rational_comm hτ p v

/-- **Commutation on all affine points.** -/
theorem affineMatrix_comm [IsReduced G.X.left] (hD : HasDenseRationalPoints F G.X)
    {τ : Space G →ₗ[F] Space G} (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (S : CommAlgCat.{u} (CommRingCat.of F))
    (g : (algSpec (CommRingCat.of F)).obj (op S) ⟶ G.X) (v : Fin d → F) :
    ((Lie.adjointRepresentation c).affineMatrix S g : Matrix (Fin d) (Fin d) S) *ᵥ
        ((coordMatrix c τ).map (algebraMap (CommRingCat.of F) S) *ᵥ
          (algebraMap (CommRingCat.of F) S ∘ v)) =
      (coordMatrix c τ).map (algebraMap (CommRingCat.of F) S) *ᵥ
        (((Lie.adjointRepresentation c).affineMatrix S g : Matrix (Fin d) (Fin d) S) *ᵥ
          (algebraMap (CommRingCat.of F) S ∘ v)) := by
  rw [← coordinates_slicePoint, ← coordinates_linearSlicePoint, slicePoint_eq hD hτ]

/-- Scalar extension of a rational Lie element, in finite Lie coordinates. -/
theorem equiv_lieKernelMapLinear (A : Type u) [CommRing A] [Algebra (CommRingCat.of F) A]
    (x : Space G) :
    c.equiv (.of (CommRingCat.of F) A)
        (lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) x) =
      algebraMap (CommRingCat.of F) A ∘ baseEquiv c x :=
  c.naturality (CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of F) A)) x

/-- The adjoint action on an affine test, in finite Lie coordinates. -/
theorem equiv_adjoint (A : Type u) [CommRing A] [Algebra (CommRingCat.of F) A]
    (h : Lie.AffinePoints G A) (X : Additive (lieKernel G A)) :
    c.equiv (.of (CommRingCat.of F) A) (adjoint G A h X) =
      ((Lie.adjointRepresentation c).affineMatrix (.of (CommRingCat.of F) A) h :
        Matrix (Fin d) (Fin d) A) *ᵥ c.equiv (.of (CommRingCat.of F) A) X := by
  rw [← affineAction_apply, Lie.adjointRepresentation_affineAction]

theorem algebraMap_comp_mulVec {A : Type u} [CommRing A] [Algebra (CommRingCat.of F) A]
    (T : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    algebraMap (CommRingCat.of F) A ∘ (T *ᵥ v) =
      T.map (algebraMap (CommRingCat.of F) A) *ᵥ (algebraMap (CommRingCat.of F) A ∘ v) := by
  funext i
  exact RingHom.map_mulVec _ T v i

/-- An affine point fixing the scalar extension of `x` also fixes that of `τ x`. -/
theorem adjoint_fixed_map [LocallyOfFiniteType G.X.hom] [IsReduced G.X.left] (hD : HasDenseRationalPoints F G.X)
    {τ : Space G →ₗ[F] Space G} (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (A : Type u) [CommRing A] [Algebra (CommRingCat.of F) A] (h : Lie.AffinePoints G A)
    (x : Space G)
    (hx : adjoint G A h (lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) x) =
      lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) x) :
    adjoint G A h (lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) (τ x)) =
      lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) (τ x) := by
  let c := Lie.finiteCoordinates G
  have hx' := congrArg (c.equiv (.of (CommRingCat.of F) A)) hx
  rw [equiv_adjoint, equiv_lieKernelMapLinear] at hx'
  apply (c.equiv (.of (CommRingCat.of F) A)).injective
  rw [equiv_adjoint, equiv_lieKernelMapLinear, baseEquiv_apply, algebraMap_comp_mulVec]
  have hcomm := affineMatrix_comm (c := c) hD hτ (.of (CommRingCat.of F) A) h (baseEquiv c x)
  exact hcomm.trans (congrArg _ hx')

omit [IsAffineHom G.X.hom] in
theorem commute_constant_iff_adjoint [IsAffineHom G.X.hom] (A : Type u) [CommRing A]
    [Algebra (CommRingCat.of F) A] (h : Lie.AffinePoints G A) (X : lieKernel G (CommRingCat.of F)) :
    Commute (Lie.constant G h) (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) X).val ↔
      adjoint G A h (lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A)
          (Additive.ofMul X)) =
        lieKernelMapLinear G (Algebra.ofId (CommRingCat.of F) A) (Additive.ofMul X) := by
  rw [Lie.commute_constant_iff, ← Lie.mem_elementCentralizer_affine_iff,
    Lie.mem_elementCentralizer_adjoint_iff]

/-- **Element centralizers.** An automorphism commuting with the rational adjoint action
preserves the scheme-theoretic centralizer of every Lie element. -/
theorem elementCentralizer_map [LocallyOfFiniteType G.X.hom] [IsReduced G.X.left] (hD : HasDenseRationalPoints F G.X)
    (τ : Space G ≃ₗ[F] Space G) (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (x : Space G) :
    Lie.elementCentralizer G (Additive.toMul (τ x)) = Lie.elementCentralizer G (Additive.toMul x) := by
  have hτ' : ∀ (g : rationalPoints G) y, τ.symm (g • y) = g • τ.symm y := by
    intro g y
    apply τ.injective
    rw [hτ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  ext U g
  rw [Lie.mem_elementCentralizer, Lie.mem_elementCentralizer]
  refine forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun a => ?_
  rw [commute_constant_iff_adjoint, commute_constant_iff_adjoint, ofMul_toMul, ofMul_toMul]
  constructor
  · intro h
    have := adjoint_fixed_map hD (τ := τ.symm.toLinearMap) hτ' A (a ≫ g) (τ x) h
    have hs : (τ.symm.toLinearMap : Space G →ₗ[F] Space G) (τ x) = x := τ.symm_apply_apply x
    rw [hs] at this
    exact this
  · exact adjoint_fixed_map hD (τ := τ.toLinearMap) hτ A (a ≫ g) x

/-- The tangent matrix of the coordinate adjoint representation commutes with the
coordinate matrix of `τ`. -/
theorem tangentMatrix_comm [IsReduced G.X.left] (hD : HasDenseRationalPoints F G.X)
    {τ : Space G →ₗ[F] Space G} (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (y : Space G) (v : Fin d → F) :
    (Lie.adjointRepresentation c).tangentMatrix F (Additive.toMul y) *ᵥ
        (coordMatrix c τ *ᵥ v) =
      coordMatrix c τ *ᵥ
        ((Lie.adjointRepresentation c).tangentMatrix F (Additive.toMul y) *ᵥ v) := by
  have h := affineMatrix_comm (c := c) hD hτ (.of (CommRingCat.of F) (DualNumber F))
    (Additive.toMul y).val v
  rw [Lie.affineMatrix_lieKernel_eq, GeneralLinear.DualNumber.matrixUnit_val] at h
  funext i
  have hi := congrArg (fun z => (z i).snd) h
  have hs : ∀ (p : Prop) [Decidable p],
      TrivSqZeroExt.snd (if p then (1 : DualNumber F) else 0) = 0 := by
    intro p _
    split_ifs <;> simp
  simpa [Matrix.mulVec, dotProduct, GeneralLinear.DualNumber.epsilonMatrix, Matrix.add_apply,
    Matrix.one_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.algebraMap_eq_inl, hs] using hi

set_option maxRecDepth 8192 in
/-- **Brackets.** An endomorphism commuting with the rational adjoint action commutes with
every inner derivation `ad y`. -/
theorem map_lie [LocallyOfFiniteType G.X.hom] [IsReduced G.X.left]
    (hD : HasDenseRationalPoints F G.X)
    {τ : Space G →ₗ[F] Space G} (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (y x : Space G) : τ ⁅y, x⁆ = ⁅y, τ x⁆ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let c := Lie.finiteCoordinates G
  have hb : ∀ z : Space G, baseEquiv c ⁅y, z⁆ =
      (Lie.adjointRepresentation c).tangentMatrix F (Additive.toMul y) *ᵥ baseEquiv c z :=
    fun z => (Lie.adjointKernelDifferential_mulVec_base c y z).symm
  apply (baseEquiv c).injective
  rw [baseEquiv_apply c τ, hb x, hb (τ x), baseEquiv_apply c τ x,
    tangentMatrix_comm (c := c) hD hτ]

/-- A connected reductive group over a nonarchimedean local field is reduced and has dense
rational points. -/
theorem reduced_dense [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hG : IsConnectedReductive G) : IsReduced G.X.left ∧ HasDenseRationalPoints F G.X := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  exact ⟨Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom,
    hasDenseRationalPoints_of_localField F G⟩

end ChangeAdjoint

end Langlands.Endoscopy.LieKernel
