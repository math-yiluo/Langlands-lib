import Langlands.Endoscopy.Weighted.FacetOrbitDepthMatrix
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel
import Langlands.GroupScheme.SplitExistence.TorusWeights
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Lie.BaseChange

/-! # Matrix coordinates of a chart from a Chevalley model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A Chevalley group is affine over its base. -/
local instance chevGroupAffine {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {Q : RootDatum J X Y} {b : Q.Base} {E : ChevalleyData Q b} {L : Type u} [Field L]
    (H : E.ChevGroup L) : IsAffineHom H.H.X.hom :=
  H.affine

/-- The torus isomorphism of the pinned comparison from a Chevalley model carries
the model character of `χ` to `χ`. -/
theorem chevalleyIso_charOf {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {E : ChevalleyData p.rootDatum p.base}
    (H : E.ChevGroup L) (χ : characterLattice p.torus) :
    characterLattice.congr (p.chevalleyIso H).torusIso (charOf L χ) = χ := by
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  have h := LinearEquiv.congr_fun (p.chevalleyIso_lattices H).1 (charOf L χ)
  change characterLattice.congr (p.chevalleyIso H).torusIso (charOf L χ) =
    (p.chevalleyPinningEquiv H).weightEquiv (charOf L χ) at h
  rw [h]
  change (chevDatumEquiv L p.rootDatum).weightEquiv.symm (charOf L χ) = χ
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.weightEquiv_apply]
  exact (charEquiv_apply L χ).symm

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] rootsFinite affineBaseChange

namespace Chart

variable (M : Chart W P)

/-- Conjugation by the conjugator of the chart and then by its inverse is the
identity. -/
theorem adjoint_inv_adjoint (z : Additive (lieKernel M.G K)) :
    adjoint M.G K M.g⁻¹ (adjoint M.G K M.g z) = z := by
  change (adjoint M.G K M.g⁻¹ * adjoint M.G K M.g) z = z
  rw [← map_mul, inv_mul_cancel, map_one]
  all_goals rfl

/-- The weight of an index of the representation of a Chevalley model, in the
character lattice of the based datum. -/
def modelWeight (E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base)
    (c : Fin E.n) : D.X :=
  M.L.weight.symm (E.wt c)

/-- The weights of a Chevalley model span the character lattice. -/
theorem modelWeight_span (E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base) :
    Submodule.span ℤ (Set.range (M.modelWeight E)) = ⊤ := by
  have h : Submodule.span ℤ (Set.range E.wt) = ⊤ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_int_eq_addSubgroupClosure, E.closure_range_wt, Submodule.top_toAddSubgroup]
  have himage : Set.range (M.modelWeight E) =
      (M.L.weight.symm.toLinearMap) '' Set.range E.wt := by
    rw [← Set.range_comp]
    rfl
  rw [himage, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top]
  exact M.L.weight.symm.surjective

/-- Matrix coordinates of the geometric Lie algebra: undo the conjugator of the
chart, pass to the model through `ψ`, and take the matrix of the model. -/
def modelMap {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K) (ψ : H.H ≅ extG M.G) :
    Additive (lieKernel M.G K) →ₗ[K] Matrix (Fin E.n) (Fin E.n) K where
  toFun z := H.lieMat K (Lie.targetMapLinear ψ.inv K
    ((Lie.kernelBaseChangeLinearEquiv F K M.G K).symm (adjoint M.G K M.g⁻¹ z)))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]

theorem modelMap_apply {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K) (ψ : H.H ≅ extG M.G) (z : Additive (lieKernel M.G K)) :
    M.modelMap H ψ z = H.lieMat K (Lie.targetMapLinear ψ.inv K
      ((Lie.kernelBaseChangeLinearEquiv F K M.G K).symm (adjoint M.G K M.g⁻¹ z))) :=
  rfl

/-- The matrix of the root vector of `a` in the model. -/
def modelRoot {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K) (ψ : H.H ≅ extG M.G) (a : W) : Matrix (Fin E.n) (Fin E.n) K :=
  H.lieMat K (Lie.targetMapLinear ψ.inv K (M.raw a))

/-- The matrix of a root vector of the chart is its model matrix. -/
theorem modelMap_root {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K) (ψ : H.H ≅ extG M.G) (a : W) :
    M.modelMap H ψ (adjoint M.G K M.g (Lie.kernelBaseChangeLinearEquiv F K M.G K (M.raw a))) =
      M.modelRoot H ψ a := by
  simp only [modelMap_apply, modelRoot]
  rw [adjoint_inv_adjoint, LinearEquiv.symm_apply_apply]

/-- The matrix of a toral vector in the model is diagonal, with the values of the
tangent vector on the weights. -/
theorem model_toralVector {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    {H : E.ChevGroup K} {ψ : H.H ≅ extG M.G}
    {τ : Tk (X := characterLattice M.p.toSplitPinning.torus) K ≅ M.p.toSplitPinning.torus}
    (hsq : H.t ≫ ψ.hom = CommGroupScheme.groupHom τ.hom ≫ M.p.toSplitPinning.inclusion)
    (hτ : ∀ χ, characterLattice.congr τ (charOf K χ) = χ)
    (ξ : lieKernel M.p.toSplitPinning.torus.toGrp K) :
    H.lieMat K (Lie.targetMapLinear ψ.inv K (toralVector M.p.toSplitPinning ξ)) =
      Matrix.diagonal (fun c => (Lie.characterValue (E.wt c) ξ.val : DualNumber K).snd) := by
  have hinv := torusTransport_inverse_square τ ψ hsq
  have hcomp : M.p.toSplitPinning.inclusion ≫ ψ.inv ≫ H.i =
      CommGroupScheme.groupHom τ.inv ≫ E.torusToGL K := by
    rw [← Category.assoc, hinv, Category.assoc, H.t_comp]
  have hval : (Additive.toMul (Lie.targetMapLinear ψ.inv K
      (toralVector M.p.toSplitPinning ξ))).val ≫ H.i.hom.hom =
      (ξ.val ≫ (CommGroupScheme.groupHom τ.inv).hom.hom) ≫ (E.torusToGL K).hom.hom := by
    change ((ξ.val ≫ M.p.toSplitPinning.inclusion.hom.hom) ≫ ψ.inv.hom.hom) ≫ H.i.hom.hom = _
    simp only [Category.assoc, ← Grp.comp_hom_hom]
    rw [hcomp]
  rw [H.lieMat_apply, hval, E.affinePointsEquiv_torusToGL]
  ext c d
  simp only [GeneralLinear.DualNumber.coefficients, Matrix.of_apply, coe_torusHom,
    Matrix.diagonal_apply]
  split_ifs with hcd
  · subst hcd
    have h1 := characterValue_charOf (DualNumber K) (E.wt c)
      (ξ.val ≫ (CommGroupScheme.groupHom τ.inv).hom.hom)
    rw [← Lie.characterValue_comp, ← characterLattice.congr_apply, hτ] at h1
    rw [← h1]
  · rfl

/-- The matrix of a toral vector of the chart is the diagonal matrix of its values
on the weights. -/
theorem modelMap_toral {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    {H : E.ChevGroup K} {ψ : H.H ≅ extG M.G}
    {τ : Tk (X := characterLattice M.p.toSplitPinning.torus) K ≅ M.p.toSplitPinning.torus}
    (hsq : H.t ≫ ψ.hom = CommGroupScheme.groupHom τ.hom ≫ M.p.toSplitPinning.inclusion)
    (hτ : ∀ χ, characterLattice.congr τ (charOf K χ) = χ) (Y : ToralPoint D K) :
    M.modelMap H ψ (M.expand (Y, 0)) = Matrix.diagonal (fun c => Y (M.modelWeight E c)) := by
  obtain ⟨ξ, hξ, hY⟩ := M.toral Y
  rw [hY, modelMap_apply, adjoint_inv_adjoint, LinearEquiv.symm_apply_apply,
    M.model_toralVector hsq hτ]
  congr 1
  funext c
  have h := M.L.coordinates_apply Y (M.modelWeight E c)
  simp only [modelWeight, LinearEquiv.apply_symm_apply] at h ⊢
  rw [← h]
  exact (hξ (E.wt c)).symm

/-- The matrix of a vector of the chart in split coordinates. -/
theorem modelMap_expand {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    {H : E.ChevGroup K} {ψ : H.H ≅ extG M.G}
    {τ : Tk (X := characterLattice M.p.toSplitPinning.torus) K ≅ M.p.toSplitPinning.torus}
    (hsq : H.t ≫ ψ.hom = CommGroupScheme.groupHom τ.hom ≫ M.p.toSplitPinning.inclusion)
    (hτ : ∀ χ, characterLattice.congr τ (charOf K χ) = χ) (Y : ToralPoint D K) (z : W → K) :
    M.modelMap H ψ (M.expand (Y, z)) =
      Matrix.diagonal (fun c => Y (M.modelWeight E c)) + ∑ a, z a • M.modelRoot H ψ a := by
  have hsplit : ((Y, z) : ToralPoint D K × (W → K)) = (Y, 0) + (0, z) := by simp
  rw [hsplit, map_add, map_add, M.roots z, map_sum, M.modelMap_toral hsq hτ]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, modelMap_root]

/-- The model root matrix of `a` is supported where the weights differ by the root
of `a`. -/
theorem modelRoot_support {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    {H : E.ChevGroup K} {ψ : H.H ≅ extG M.G}
    {τ : Tk (X := characterLattice M.p.toSplitPinning.torus) K ≅ M.p.toSplitPinning.torus}
    (hsq : H.t ≫ ψ.hom = CommGroupScheme.groupHom τ.hom ≫ M.p.toSplitPinning.inclusion)
    (hτ : ∀ χ, characterLattice.congr τ (charOf K χ) = χ)
    (a : W) (c c' : Fin E.n) (hne : M.modelRoot H ψ a c c' ≠ 0) :
    M.modelWeight E c = M.modelWeight E c' + D.datum.root a := by
  have hx := (lieKernelHomLinear_mem_weightSpace_transport_iff τ ψ hsq
    (charOf K (M.L.weight (D.datum.root a)))
    (Lie.targetMapLinear ψ.inv K (M.raw a))).mp (by
      rw [hτ, Lie.targetMapLinear_inv_hom]
      exact M.mem a)
  have hw : E.wt c - E.wt c' = M.L.weight (D.datum.root a) :=
    H.isWeightMatrix_of_mem_weightSpace _ hx c c' hne
  apply M.L.weight.injective
  simp only [modelWeight, map_add, LinearEquiv.apply_symm_apply]
  rw [← hw]
  abel

/-- Conjugation by a geometric point is conjugation by an invertible matrix in the
model coordinates. -/
theorem modelMap_conjugate {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    {H : E.ChevGroup K} {ψ : H.H ≅ extG M.G} (g : GeometricLie.Points K M.G) :
    ∃ Q : GL (Fin E.n) K, ∀ z, M.modelMap H ψ (adjoint M.G K g z) =
      (Q : Matrix (Fin E.n) (Fin E.n) K) * M.modelMap H ψ z *
        ((Q⁻¹ : GL (Fin E.n) K) : Matrix (Fin E.n) (Fin E.n) K) := by
  refine ⟨GeneralLinear.affinePointsEquiv (Fin E.n) (CommRingCat.of K) (CommAlgCat.of K K)
    (((Lie.affineBaseChangeEquiv F K M.G K).symm (M.g⁻¹ * g * M.g) ≫ ψ.inv.hom.hom) ≫
      H.i.hom.hom), fun z => ?_⟩
  have hz : adjoint M.G K M.g⁻¹ (adjoint M.G K g z) =
      adjoint M.G K (M.g⁻¹ * g * M.g) (adjoint M.G K M.g⁻¹ z) := by
    change (adjoint M.G K M.g⁻¹ * adjoint M.G K g) z =
      (adjoint M.G K (M.g⁻¹ * g * M.g) * adjoint M.G K M.g⁻¹) z
    rw [← map_mul, ← map_mul, mul_inv_cancel_right]
  have hκ (h' : Lie.AffinePoints M.G K) (v : Additive (lieKernel M.G K)) :
      (Lie.kernelBaseChangeLinearEquiv F K M.G K).symm (adjoint M.G K h' v) =
        adjoint (extG M.G) K ((Lie.affineBaseChangeEquiv F K M.G K).symm h')
          ((Lie.kernelBaseChangeLinearEquiv F K M.G K).symm v) := by
    rw [LinearEquiv.symm_apply_eq, Lie.kernelBaseChangeLinearEquiv_adjoint,
      MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [modelMap_apply]
  rw [hz, hκ (M.g⁻¹ * g * M.g), SplitExistence.targetMapLinear_adjoint, H.lieMat_adjoint]

/-- Matrix coordinates of a chart from a Chevalley model compatible with the
pinned torus, whose root matrices have entries of nonnegative valuation. -/
def matrixRealizationOfModel {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K) (ψ : H.H ≅ extG M.G)
    (τ : Tk (X := characterLattice M.p.toSplitPinning.torus) K ≅ M.p.toSplitPinning.torus)
    (hsq : H.t ≫ ψ.hom = CommGroupScheme.groupHom τ.hom ≫ M.p.toSplitPinning.inclusion)
    (hτ : ∀ χ, characterLattice.congr τ (charOf K χ) = χ)
    (hint : ∀ (a : W) (c c' : Fin E.n), 0 ≤ ord (M.modelRoot H ψ a c c')) :
    M.MatrixRealization (Fin E.n) where
  weight := M.modelWeight E
  span := M.modelWeight_span E
  map := M.modelMap H ψ
  rootMatrix := M.modelRoot H ψ
  integral := hint
  support := M.modelRoot_support hsq hτ
  expand := M.modelMap_expand hsq hτ
  conjugate := M.modelMap_conjugate

/-- Matrix coordinates of a chart from a Chevalley model of its pinning, compared
with the geometric group by the pinned comparison, whose root matrices have entries
of nonnegative valuation. -/
def matrixRealizationOfChevalley {E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (H : E.ChevGroup K)
    (hint : ∀ (a : W) (c c' : Fin E.n),
      0 ≤ ord (M.modelRoot H (M.p.toSplitPinning.chevalleyIso H).groupIso a c c')) :
    M.MatrixRealization (Fin E.n) :=
  M.matrixRealizationOfModel H (M.p.toSplitPinning.chevalleyIso H).groupIso
    (M.p.toSplitPinning.chevalleyIso H).torusIso (M.p.toSplitPinning.chevalleyIso H).square
    (chevalleyIso_charOf M.p.toSplitPinning H) hint

end Chart

/-- For every chart built from words, some Chevalley model of its pinning over the
separable closure, compared with the geometric group by the pinned comparison, has
root matrices with entries of nonnegative valuation. -/
def IntegralModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {M : Chart W P} {w : Words W},
    M.FromWords w →
      ∃ (E : ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base)
        (H : E.ChevGroup (SeparableClosure F)),
        ∀ (a : W) (c c' : Fin E.n),
          0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
            (M.modelRoot H (M.p.toSplitPinning.chevalleyIso H).groupIso a c c')

/-- Integral Chevalley models of the charts built from words give their matrix
coordinates. -/
theorem matrixRealization_of_integralModel (h : IntegralModelStatement.{i,x,y,r,u}) :
    MatrixRealizationStatement.{i,x,y,r,u} := by
  intro D W k _ _ F _ _ _ _ A B P M w hM
  obtain ⟨E, H, hint⟩ := h hM
  exact ⟨Fin E.n, inferInstance, inferInstance, ⟨M.matrixRealizationOfChevalley H hint⟩⟩

/-- Integral Chevalley models of the charts built from words give the orbit depth
bound for every chart normalized by words. -/
theorem orbitDepth_of_integralModel (h : IntegralModelStatement.{i,x,y,r,u}) :
    OrbitDepthStatement.{i,x,y,r,u} :=
  orbitDepth_of_matrixRealization (matrixRealization_of_integralModel h)

end Langlands.Endoscopy.Weighted.Facet
