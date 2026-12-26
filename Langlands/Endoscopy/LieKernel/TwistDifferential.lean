import Langlands.GroupScheme.Lie.BaseChangeIsoDifferential
import Langlands.GroupScheme.AlgClosedPointHomExt
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof

/-! # Differentials of point identities through a twist

Let `φ : G_K ≅ S_K` be an isomorphism of the base changes to an algebraically closed field `K`
of two affine group schemes over `F`, and `ψ : G(K) ≃* S(K)` the induced map on `K`-points. If
two homomorphisms `f : T ⟶ G` and `g : T ⟶ S` satisfy `g(t) = c ψ(f(t)) c⁻¹` for every
`K`-point `t` of `T`, with `c ∈ S(K)` fixed and `T_K` reduced, then the base change of `g` is the
base change of `f` followed by `φ` and the inner automorphism of `c`
(`baseChange_map_eq_comp_innerIso`), and the differentials satisfy
`dg = Ad(c) ∘ dφ ∘ df` on `Lie(T)(K)` (`targetMapLinear_eq_adjoint_baseChangeIsoDifferential`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

section Points

/-- On a section the two descriptions of the comparison with coefficient points agree. -/
theorem basePoints_eq_sectionsCoeff (M : GroupScheme (Spec (CommRingCat.of F)))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj M).X) :
    TransferFactor.basePoints F K M p =
      ((AffineWeil.sectionsCoeffEquiv K ((BC).obj M)).trans (Lie.affineBaseChangeEquiv F K M K)) p :=
  rfl

theorem basePoints_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    TransferFactor.basePoints F K M (Weighted.GeometricLie.sectionOver K g) = g := by
  rw [basePoints_eq_sectionsCoeff, MulEquiv.trans_apply, Weighted.GeometricLie.sectionOver,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The comparison `affinePointsBaseChangeMulEquiv` inverts `affineBaseChangeEquiv`. -/
theorem affinePointsBaseChangeMulEquiv_affineBaseChangeEquiv
    (M : GroupScheme (Spec (CommRingCat.of F)))
    (y : ((BC).obj M).affinePoints (CommAlgCat.of K K)) :
    affinePointsBaseChangeMulEquiv F K K M (Lie.affineBaseChangeEquiv F K M K y) = y := by
  apply (Lie.affineBaseChangeEquiv F K M K).injective
  exact affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv F K K M _

variable {G S : GroupScheme (Spec (CommRingCat.of F))}

/-- If `φ` induces `ψ` on `K`-points, composing a `K`-point of `G_K` with `φ` corresponds to
applying `ψ`. -/
theorem basePoints_comp_iso (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (q : rationalPoints ((BC).obj G)) :
    TransferFactor.basePoints F K S (q ≫ φ.hom.hom.hom) = ψ (TransferFactor.basePoints F K G q) := by
  have hq : AffineWeil.sectionsCoeffEquiv K ((BC).obj S) (q ≫ φ.hom.hom.hom) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (AffineWeil.sectionsCoeffEquiv K _ q) :=
    AffineWeil.sectionsCoeffEquiv_target K _ φ.hom q
  have hy := affinePointsBaseChangeMulEquiv_affineBaseChangeEquiv G
    (AffineWeil.sectionsCoeffEquiv K _ q)
  rw [basePoints_eq_sectionsCoeff, basePoints_eq_sectionsCoeff, MulEquiv.trans_apply,
    MulEquiv.trans_apply, hq]
  conv_lhs => rw [← hy]
  rw [← hψ, affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv]

theorem constantPoint_base (M : GroupScheme (Spec (CommRingCat.of K)))
    (c : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ M.X) :
    M.constantPoint c (Over.mk (𝟙 (Spec (CommRingCat.of K)))) = c := by
  rw [GroupScheme.constantPoint]
  convert Category.id_comp c
  ext
  simp

end Points

section Twist

variable [IsAlgClosed K] {G S T : GroupScheme (Spec (CommRingCat.of F))}

local instance twistDifferential_baseChangeAffine (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance twistDifferential_baseChangeFiniteType
    (M : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType M.X.hom] :
    LocallyOfFiniteType ((BC).obj M).X.hom := by
  change LocallyOfFiniteType (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- A `K`-point identity `g(t) = c ψ(f(t)) c⁻¹` on a reduced `T_K` is an identity of
homomorphisms of group schemes over `K`. -/
theorem baseChange_map_eq_comp_innerIso [IsAffineHom S.X.hom] [LocallyOfFiniteType S.X.hom]
    [LocallyOfFiniteType T.X.hom] [IsReduced ((BC).obj T).X.left]
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (f : T ⟶ G) (g : T ⟶ S) (c : S.affinePoints (CommAlgCat.of F K))
    (h : ∀ t : T.affinePoints (CommAlgCat.of F K),
      affinePointsTarget T g (CommAlgCat.of F K) t =
        c * ψ (affinePointsTarget T f (CommAlgCat.of F K) t) * c⁻¹) :
    (BC).map g = (BC).map f ≫ φ.hom ≫
      ((BC).obj S |>.innerIso (Weighted.GeometricLie.sectionOver K c)).hom := by
  apply hom_ext_of_basePoints
  intro p
  apply (TransferFactor.basePoints F K S).injective
  rw [TransferFactor.basePoints_comp_baseChange g p, h, Grp.comp_hom_hom,
    Grp.comp_hom_hom, ← Category.assoc,
    ← Category.assoc, comp_innerIso_hom, constantPoint_base, map_mul, map_mul, map_inv,
    basePoints_sectionOver, Category.assoc]
  rw [show p ≫ ((BC).map f).hom.hom ≫ φ.hom.hom.hom =
      (p ≫ ((BC).map f).hom.hom) ≫ φ.hom.hom.hom from (Category.assoc _ _ _).symm,
    basePoints_comp_iso φ ψ hψ, TransferFactor.basePoints_comp_baseChange f p]

/-- The differential form of a `K`-point identity `g(t) = c ψ(f(t)) c⁻¹`: on `Lie(T)(K)`,
`dg = Ad(c) ∘ dφ ∘ df`, where `dφ` is `baseChangeIsoDifferential F K φ`. -/
theorem targetMapLinear_eq_adjoint_baseChangeIsoDifferential [IsAffineHom G.X.hom]
    [IsAffineHom S.X.hom] [IsAffineHom T.X.hom] [LocallyOfFiniteType S.X.hom]
    [LocallyOfFiniteType T.X.hom] [IsReduced ((BC).obj T).X.left]
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (f : T ⟶ G) (g : T ⟶ S) (c : S.affinePoints (CommAlgCat.of F K))
    (h : ∀ t : T.affinePoints (CommAlgCat.of F K),
      affinePointsTarget T g (CommAlgCat.of F K) t =
        c * ψ (affinePointsTarget T f (CommAlgCat.of F K) t) * c⁻¹)
    (x : Additive (lieKernel T K)) :
    Lie.targetMapLinear g K x =
      adjoint S K c (Lie.baseChangeIsoDifferential F K φ (Lie.targetMapLinear f K x)) := by
  have e := baseChange_map_eq_comp_innerIso φ ψ hψ f g c h
  rw [← LinearEquiv.apply_symm_apply (Lie.kernelBaseChangeLinearEquiv F K T K) x,
    ← Lie.kernelBaseChangeLinearEquiv_target F K K g, e, Lie.targetMapLinear_comp,
    Lie.targetMapLinear_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    Lie.targetMapLinear_innerIso, Lie.kernelBaseChangeLinearEquiv_adjoint,
    Weighted.GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver,
    ← Lie.kernelBaseChangeLinearEquiv_target F K K f, Lie.baseChangeIsoDifferential_apply,
    LinearEquiv.symm_apply_apply]

end Twist

end Langlands.Endoscopy.LieKernel
