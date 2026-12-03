import Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.ActionBaseChange

/-! # Generic comparison of the differential of integral conjugation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M N : IntegralModel R K G)
  (a : AutomorphicAction M.group N.group)

local notation "b" => Spec.algebraMap R K

omit [IsAffineHom G.X.hom] in
private theorem genericPointsEquiv_genericIso (W : IntegralModel R K G)
    {T : Over (Spec (CommRingCat.of K))} (x : T ⟶ W.genericFibre.X) :
    W.genericPointsEquiv T (x ≫ W.genericIso.hom.hom.hom) =
      baseChangePointsEquiv b W.group T x := by
  change baseChangePointsEquiv b W.group T
    ((x ≫ W.genericIso.hom.hom.hom) ≫ W.genericIso.inv.hom.hom) = _
  rw [Category.assoc, W.genericIso_hom_inv_hom, Category.comp_id]

variable (ha : ∀ (T : Over (Spec (CommRingCat.of K))) (g z : T ⟶ G.X),
  a.act (M.genericPointsEquiv T g) (N.genericPointsEquiv T z) =
    N.genericPointsEquiv T (g * z * g⁻¹))

include ha in
omit [IsAffineHom G.X.hom] in
private theorem baseChange_act_genericIso {T : Over (Spec (CommRingCat.of K))}
    (g : T ⟶ M.genericFibre.X) (z : T ⟶ N.genericFibre.X) :
    (a.baseChange b).act g z ≫ N.genericIso.hom.hom.hom =
      (g ≫ M.genericIso.hom.hom.hom) * (z ≫ N.genericIso.hom.hom.hom) *
        (g ≫ M.genericIso.hom.hom.hom)⁻¹ := by
  apply (N.genericPointsEquiv T).injective
  rw [genericPointsEquiv_genericIso, AutomorphicAction.baseChangePointsEquiv_act,
    ← genericPointsEquiv_genericIso M, ← genericPointsEquiv_genericIso N]
  exact ha T _ _

include ha in
private theorem baseChange_differential_genericIso
    (g : Lie.AffinePoints M.genericFibre K)
    (z : Additive (lieKernel N.genericFibre K)) :
    Lie.targetMapLinear N.genericIso.hom K ((a.baseChange b).differential g z) =
      GroupScheme.adjoint G K (g ≫ M.genericIso.hom.hom.hom)
        (Lie.targetMapLinear N.genericIso.hom K z) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [lieKernelHomLinear_val, AutomorphicAction.differential_val, adjoint_val]
  have hg : Lie.constant M.genericFibre g ≫ M.genericIso.hom.hom.hom =
      Lie.constant G (g ≫ M.genericIso.hom.hom.hom) :=
    Category.assoc _ _ _
  rw [← hg]
  exact baseChange_act_genericIso M N a ha (Lie.constant M.genericFibre g) z.toMul.val

include ha in
/-- Differentiating an integral action with generic fibre conjugation intertwines its action on
the integral Lie module with the adjoint action of the section's generic point. -/
theorem lieMap_differential_of_genericConjugation (x : M.integralSections) (X : N.LieModule) :
    N.lieMap (a.differential (AffineWeil.sectionsCoeffEquiv R M.group x) X) =
      GenericLie.adjoint R (M.integralPointMap x) (N.lieMap X) := by
  rw [N.lieMap_apply, a.differential_naturality, N.lieMap_apply, GenericLie.adjoint_apply,
    M.sectionsCoeffEquiv_integralPointMap]
  generalize lieKernelMapLinear N.group (Algebra.ofId R K) X = Y
  generalize Lie.affineMap M.group (Algebra.ofId R K)
    (AffineWeil.sectionsCoeffEquiv R M.group x) = h
  obtain ⟨Z, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv R K N.group K).surjective Y
  obtain ⟨g, rfl⟩ := (Lie.affineBaseChangeEquiv R K M.group K).surjective h
  rw [← a.differential_baseChange R K, MulEquiv.symm_apply_apply]
  simp only [genericLieEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]
  exact congrArg (GenericLie.equiv R G).symm (baseChange_differential_genericIso M N a ha g Z)

omit [IsDomain R] in
private theorem affineBaseChangeEquiv_section {k : Type u} [CommRing k] [Algebra R k]
    (H : GroupScheme (Spec (CommRingCat.of R))) (x : rationalPoints H) :
    Lie.affineBaseChangeEquiv R k H k
      (AffineWeil.sectionsCoeffEquiv k ((GroupScheme.baseChange (algebraBaseMap R k)).obj H)
        (baseChangeSectionHom (algebraBaseMap R k) H x)) =
      Lie.affineMap H (Algebra.ofId R k) (AffineWeil.sectionsCoeffEquiv R H x) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeSectionHom_fst]
  change algebraBaseMap R k ≫ x.left =
    algebraBaseMap R k ≫ (AffineWeil.sectionsCoeffEquiv R H x).left
  rw [AffineWeil.sectionsCoeffEquiv_left]

private local instance baseChange_isAffineHom {k : Type u} [CommRing k]
    (b' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (H : GroupScheme (Spec (CommRingCat.of R))) [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange b').obj H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom b')
  infer_instance

omit [IsDomain R] in
private theorem baseChange_differential_section_transport
    {k : Type u} [CommRing k] {b₁ b₂ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)}
    (hb : b₁ = b₂) {H U : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom U.X.hom]
    (a : AutomorphicAction H U) (x : rationalPoints H)
    (Z : Additive (lieKernel ((GroupScheme.baseChange b₁).obj U) k)) :
    lieKernelLinearEquiv (eqToIso (congrArg (fun β => (GroupScheme.baseChange β).obj U) hb)) k
      ((a.baseChange b₁).differential (AffineWeil.sectionsCoeffEquiv k ((GroupScheme.baseChange b₁).obj H)
        (baseChangeSectionHom b₁ H x)) Z) =
    (a.baseChange b₂).differential (AffineWeil.sectionsCoeffEquiv k ((GroupScheme.baseChange b₂).obj H)
      (baseChangeSectionHom b₂ H x))
      (lieKernelLinearEquiv (eqToIso (congrArg (fun β => (GroupScheme.baseChange β).obj U) hb)) k Z) := by
  subst b₂
  have hid (Y : Additive (lieKernel ((GroupScheme.baseChange b₁).obj U) k)) :
      lieKernelLinearEquiv (Iso.refl _) k Y = Y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [lieKernelLinearEquiv_val, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
  simp only [eqToIso_refl, hid]

variable [IsLocalRing R]

local notation "k" => IsLocalRing.ResidueField R

set_option maxHeartbeats 600000 in
/-- Reduction of an integral differential is the special-fibre differential at the
reduction of the acting section. -/
theorem lieReduction_differential (x : M.integralSections) (X : N.LieModule) :
    (GenericLie.equiv R N.specialFibre)
      (N.lieReduction (a.differential (AffineWeil.sectionsCoeffEquiv R M.group x) X)) =
    (a.baseChange (residueBaseMap R)).differential
      (AffineWeil.sectionsCoeffEquiv k M.specialFibre (M.reduction x))
      ((GenericLie.equiv R N.specialFibre) (N.lieReduction X)) := by
  rw [N.lieReduction_apply, a.differential_naturality, N.lieReduction_apply]
  generalize lieKernelMapLinear N.group (Algebra.ofId R k) X = Y
  obtain ⟨Z, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv R k N.group k).surjective Y
  rw [← affineBaseChangeEquiv_section M.group x, ← a.differential_baseChange R k]
  simp only [residueLieEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]
  exact baseChange_differential_section_transport algebraBaseMap_residueField a x Z

end Langlands.GroupScheme.IntegralModel
