import Langlands.GroupScheme.IntegralModel.LieLatticeConjugation
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Dynamic.BaseChange
import Langlands.GroupScheme.Lie.ActionWeights
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Integral conjugation on the generic fibre over affine tests -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M N : IntegralModel R K G) (a : AutomorphicAction M.group N.group)

local notation "b" => Spec.algebraMap R K

omit [IsAffineHom G.X.hom] in
private theorem genericPointsEquiv_comp_genericIso (W : IntegralModel R K G)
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
private theorem act_comp_genericIso {T : Over (Spec (CommRingCat.of K))}
    (g : T ⟶ M.genericFibre.X) (z : T ⟶ N.genericFibre.X) :
    (a.baseChange b).act g z ≫ N.genericIso.hom.hom.hom =
      (g ≫ M.genericIso.hom.hom.hom) * (z ≫ N.genericIso.hom.hom.hom) *
        (g ≫ M.genericIso.hom.hom.hom)⁻¹ := by
  apply (N.genericPointsEquiv T).injective
  rw [genericPointsEquiv_comp_genericIso, AutomorphicAction.baseChangePointsEquiv_act,
    ← genericPointsEquiv_comp_genericIso M, ← genericPointsEquiv_comp_genericIso N]
  exact ha T _ _

variable {A : Type u} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

include ha in
omit [Algebra R A] [IsScalarTower R K A] in
private theorem differential_comp_genericIso
    (g : Lie.AffinePoints M.genericFibre A) (z : Additive (lieKernel N.genericFibre A)) :
    Lie.targetMapLinear N.genericIso.hom A ((a.baseChange b).differential g z) =
      GroupScheme.adjoint G A (g ≫ M.genericIso.hom.hom.hom)
        (Lie.targetMapLinear N.genericIso.hom A z) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [lieKernelHomLinear_val, AutomorphicAction.differential_val, adjoint_val]
  have hg : Lie.constant M.genericFibre g ≫ M.genericIso.hom.hom.hom =
      Lie.constant G (g ≫ M.genericIso.hom.hom.hom) :=
    Category.assoc _ _ _
  rw [← hg]
  exact act_comp_genericIso M N a ha (Lie.constant M.genericFibre g) z.toMul.val

private def genericTestLieEquiv :
    Additive (lieKernel N.group A) ≃ₗ[A] Additive (lieKernel G A) :=
  (Lie.kernelBaseChangeLinearEquiv R K N.group A).symm.trans (lieKernelLinearEquiv N.genericIso A)

private theorem genericTestLieEquiv_lieMap (X : N.LieModule) :
    genericTestLieEquiv N (lieKernelMapLinear N.group (Algebra.ofId R A) X) =
      lieKernelMapLinear G (Algebra.ofId K A) (GenericLie.equiv R G (N.lieMap X)) := by
  rw [N.lieMap_apply]
  simp only [genericTestLieEquiv, genericLieEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change Lie.targetMapLinear N.genericIso.hom A _ =
    lieKernelMapLinear G (Algebra.ofId K A) (Lie.targetMapLinear N.genericIso.hom K _)
  rw [← lieKernelTargetLinear_map]
  congr 1
  apply (Lie.kernelBaseChangeLinearEquiv R K N.group A).injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  change lieKernelMap N.group (Algebra.ofId R A) X.toMul =
    lieKernelMap N.group ((Algebra.ofId K A).restrictScalars R)
      (lieKernelMap N.group (Algebra.ofId R K) X.toMul)
  have h : Algebra.ofId R A =
      ((Algebra.ofId K A).restrictScalars R).comp (Algebra.ofId R K) :=
    AlgHom.ext (IsScalarTower.algebraMap_apply R K A)
  rw [← lieKernelMap_comp, ← h]

include ha in
/-- A weight equation for integral conjugation gives the same scalar equation for
generic adjoint action over every affine test algebra of the fraction field. -/
theorem adjoint_lieMap_of_differential_smul
    (g : Lie.AffinePoints M.genericFibre A) (X : N.LieModule) (c : A)
    (hX : a.differential (Lie.affineBaseChangeEquiv R K M.group A g)
        (lieKernelMapLinear N.group (Algebra.ofId R A) X) =
      c • lieKernelMapLinear N.group (Algebra.ofId R A) X) :
    GroupScheme.adjoint G A (g ≫ M.genericIso.hom.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId K A) (GenericLie.equiv R G (N.lieMap X))) =
      c • lieKernelMapLinear G (Algebra.ofId K A) (GenericLie.equiv R G (N.lieMap X)) := by
  have h (z : Additive (lieKernel N.group A)) :
      genericTestLieEquiv N (a.differential (Lie.affineBaseChangeEquiv R K M.group A g) z) =
        GroupScheme.adjoint G A (g ≫ M.genericIso.hom.hom.hom) (genericTestLieEquiv N z) := by
    obtain ⟨y, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv R K N.group A).surjective z
    rw [← a.differential_baseChange R K]
    simp only [genericTestLieEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact differential_comp_genericIso M N a ha g y
  rw [← genericTestLieEquiv_lieMap N, ← h, hX, map_smul]

omit [IsDomain R] [IsFractionRing R K] in
/-- The power character has the same value after changing the base of its test point. -/
theorem characterValue_powerHom_pullback (n : ℤ)
    (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of K))).toGrp A) :
    Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of R)) n)
        (Lie.affineBaseChangeEquiv R K (Gm (Spec (CommRingCat.of R))).toGrp A
          (t ≫ (Gm.baseChangeIso b).inv.hom.hom)) =
      Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of K)) n) t := by
  rw [← Lie.characterValue_baseChange R K]
  have h : characterLattice.baseChange b (Gm (Spec (CommRingCat.of R)))
        (Gm.powerHom (Spec (CommRingCat.of R)) n) =
      (Gm.commBaseChangeIso b).hom ≫ Gm.powerHom (Spec (CommRingCat.of K)) n := by
    simp only [Gm.powerHom_apply, map_zsmul, Preadditive.comp_zsmul, Category.comp_id]
    congr 1
    simp [characterLattice.baseChange_apply]
  rw [h, Lie.characterValue_comp]
  congr 1
  rw [Category.assoc]
  change t ≫ ((Gm.baseChangeIso b).inv ≫ (Gm.baseChangeIso b).hom).hom.hom = t
  rw [Iso.inv_hom_id]
  exact Category.comp_id t

omit [IsDomain R] [IsFractionRing R K] in
/-- Corresponding coefficient points give the same value of the cocharacter under base change. -/
theorem affineBaseChangeEquiv_cocharacter
    {H : GroupScheme (Spec (CommRingCat.of R))}
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ H)
    (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of K))).toGrp A) :
    Lie.affineBaseChangeEquiv R K H A (t ≫ (Dynamic.baseChangeCocharacter b χ).hom.hom) =
      Lie.affineBaseChangeEquiv R K (Gm (Spec (CommRingCat.of R))).toGrp A
        (t ≫ (Gm.baseChangeIso b).inv.hom.hom) ≫ χ.hom.hom := by
  change (Lie.affineBaseTestIso R K A).inv ≫
      baseChangePointsEquiv b H _ (t ≫ (Dynamic.baseChangeCocharacter b χ).hom.hom) =
    ((Lie.affineBaseTestIso R K A).inv ≫ baseChangePointsEquiv b
      (Gm (Spec (CommRingCat.of R))).toGrp _ (t ≫ (Gm.baseChangeIso b).inv.hom.hom)) ≫ χ.hom.hom
  rw [Dynamic.baseChangePointsEquiv_baseChangeCocharacter, Category.assoc]

include ha in
/-- The Lie map takes a differential weight of an integral cocharacter to the
same adjoint weight for its generic cocharacter. -/
theorem lieMap_mem_weightSpace
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (n : ℤ)
    (X : N.LieModule)
    (hX : X ∈ a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n)) :
    GenericLie.equiv R G (N.lieMap X) ∈ weightSpace
      (Dynamic.baseChangeCocharacter b χ ≫ M.genericIso.hom)
      (Gm.powerHom (Spec (CommRingCat.of K)) n) := by
  rw [mem_weightSpace]
  intro A _ _ t
  let : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
  let : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' rfl
  let s := t ≫ (Gm.baseChangeIso b).inv.hom.hom
  let g := t ≫ (Dynamic.baseChangeCocharacter b χ).hom.hom
  have hg : Lie.affineBaseChangeEquiv R K M.group A g =
      Lie.affineBaseChangeEquiv R K (Gm (Spec (CommRingCat.of R))).toGrp A s ≫ χ.hom.hom :=
    affineBaseChangeEquiv_cocharacter χ t
  have he := (AutomorphicAction.mem_lieWeightSpace.mp hX) A
    (Lie.affineBaseChangeEquiv R K (Gm (Spec (CommRingCat.of R))).toGrp A s)
  rw [← hg, characterValue_powerHom_pullback n t] at he
  simpa only [g, Category.assoc, Grp.comp_hom_hom] using
    adjoint_lieMap_of_differential_smul M N a ha g X _ he

end Langlands.GroupScheme.IntegralModel
