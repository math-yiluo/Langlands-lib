import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.CameralWallRegular
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-! # The absolute Lie discriminant and the split torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

section Linear

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Compute the quotient determinant using any image factorization. -/
theorem detModuloKernel_factor (i : W →ₗ[k] V) (q : V →ₗ[k] W)
    (hi : Function.Injective i) (hq : Function.Surjective q) :
    detModuloKernel (i ∘ₗ q) = LinearMap.det (q ∘ₗ i) := by
  have hk : (i ∘ₗ q).ker ≤ q.ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (hi ((LinearMap.mem_ker.mp hv).trans (map_zero i).symm))
  let φ := (i ∘ₗ q).ker.liftQ q hk
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      apply Submodule.ker_liftQ_eq_bot
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let E := LinearEquiv.ofBijective φ hφ
  unfold detModuloKernel
  refine (LinearMap.det_conj _ E).symm.trans ?_
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := E.surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem detModuloKernel_baseChange [FiniteDimensional k V] (K : Type*) [Field K] [Algebra k K]
    (A : Module.End k V) :
    detModuloKernel (A.baseChange K) = algebraMap k K (detModuloKernel A) := by
  let i := A.range.subtype
  let q := A.rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective
  have hq : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hi' : Function.Injective (i.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap i hi
  have hq' : Function.Surjective (q.baseChange K) := LinearMap.baseChange_surjective K hq
  change detModuloKernel ((i ∘ₗ q).baseChange K) = algebraMap k K (detModuloKernel (i ∘ₗ q))
  rw [LinearMap.baseChange_comp, detModuloKernel_factor _ _ hi' hq',
    detModuloKernel_factor _ _ hi hq, ← LinearMap.baseChange_comp, LinearMap.det_baseChange]

/-- A collection of independent eigenlines with nonzero eigenvalues
whose sum contains the image computes the entire quotient determinant. -/
theorem detModuloKernel_of_lines [FiniteDimensional k V] {I : Type*} [Fintype I]
    (A : Module.End k V) (W : I → Submodule k V) (d : I → k) (hind : iSupIndep W)
    (hline : ∀ i, Module.finrank k (W i) = 1) (h : A.range ≤ iSup W)
    (hd : ∀ i, d i ≠ 0) (he : ∀ i v, v ∈ W i → A v = d i • v) :
    detModuloKernel A = ∏ i, d i := by
  classical
  have hr : A.range = iSup W := by
    refine le_antisymm h (iSup_le fun i v hv => ?_)
    exact ⟨(d i)⁻¹ • v, by rw [map_smul, he i v hv, inv_smul_smul₀ (hd i)]⟩
  have dim : Fintype.card I = Module.finrank k A.range := by
    have hu : (⨆ j ∈ (Finset.univ : Finset I), W j) = iSup W :=
      iSup_congr fun j => iSup_pos (Finset.mem_univ j)
    rw [hr, ← hu, Langlands.Plancherel.finrank_biSup_eq_sum hind]
    simp [hline]
  have hex (i : I) : ∃ v : V, v ∈ W i ∧ v ≠ 0 := by
    have hz : W i ≠ ⊥ := by
      intro hz
      have hl := hline i
      rw [hz, finrank_bot] at hl
      exact Nat.zero_ne_one hl
    exact Submodule.exists_mem_ne_zero_of_ne_bot hz
  choose v hv hn using hex
  let b : I → A.range := fun i => ⟨v i, hr.symm ▸ (le_iSup W i) (hv i)⟩
  have hb : LinearIndependent k b :=
    LinearIndependent.of_comp A.range.subtype (hind.linearIndependent W hv hn)
  let B := Module.Basis.mk hb (hb.span_eq_top_of_card_eq_finrank' dim).ge
  let P : Module.End k A.range := A.rangeRestrict ∘ₗ A.range.subtype
  have hp (j : I) : P (B j) = d j • B j := by
    rw [Module.Basis.mk_apply]
    exact Subtype.ext (he j (v j) (hv j))
  have hm : LinearMap.toMatrix B B P = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, hp]
    · simp [LinearMap.toMatrix_apply, hp, h]
  have hq : Function.Surjective A.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  refine (detModuloKernel_factor A.range.subtype A.rangeRestrict Subtype.val_injective hq).trans ?_
  change LinearMap.det P = _
  rw [← LinearMap.det_toMatrix B, hm, Matrix.det_diagonal]

end Linear

open Nonstandard

/-- Product of all absolute root differentials in the ambient coordinates. -/
def ToralPoint.rootProduct {D : BasedDatum} {K : Type*} [Field K] (X : ToralPoint D K) : K :=
  let := Fintype.ofFinite D.I
  ∏ i, X (D.datum.root i)

theorem ToralRegular.rootProduct_ne_zero {D : BasedDatum} {K : Type*} [Field K]
    {X : ToralPoint D K} (h : ToralRegular X) : X.rootProduct ≠ 0 := by
  let := Fintype.ofFinite D.I
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h i

namespace GeometricLie

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (K : Type u) [Field K] [Algebra k K]

theorem discriminant_extend (x : Additive (lieKernel G k)) :
    lieDiscriminant K (lieKernelMapLinear G (Algebra.ofId k K) x) =
      algebraMap k K (lieDiscriminant k x) := by
  let E := Lie.kernelScalarExtension G K
  let A := LieAlgebra.ad k _ x
  let B := LieAlgebra.ad K _ (lieKernelMapLinear G (Algebra.ofId k K) x)
  change detModuloKernel B = algebraMap k K (detModuloKernel A)
  rw [← detModuloKernel_baseChange]
  refine Eq.trans ?_ (LeviDiscriminant.detModuloKernel_conj (A.baseChange K) E)
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := E.surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a z =>
    simp only [E, A, B, Lie.kernelScalarExtension_tmul, LinearMap.baseChange_tmul,
      LieAlgebra.ad_apply, lie_smul, Lie.lieKernelMapLinear_lie]

theorem discriminant_adjoint (g : Lie.AffinePoints G K) (x : Additive (lieKernel G K)) :
    lieDiscriminant K (adjoint G K g x) = lieDiscriminant K x := by
  let E : Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel G K) := {
    toFun := adjoint G K g
    invFun := adjoint G K g⁻¹
    left_inv := fun x => by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
    right_inv := fun x => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
    map_add' := map_add _
    map_smul' := map_smul _
    map_lie' := fun {x y} => Lie.adjoint_lie K g x y }
  exact LeviDiscriminant.lieDiscriminant_lieEquiv E x

variable (p : SplitPinning G)

theorem toral_bracket (ξ : lieKernel p.torus.toGrp k)
    (χ : characterLattice p.torus) (v : Additive (lieKernel G k))
    (hv : v ∈ weightSpace p.inclusion χ) :
    ⁅toralVector p ξ, v⁆ = (Lie.characterValue χ ξ.val : DualNumber k).snd • v := by
  let := p.isConnectedReductive.smooth
  let c := Lie.finiteCoordinates G
  apply (c.equiv (.of _ k)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket c, map_smul]
  exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c p.inclusion hv ξ

theorem discriminant_toral {ξ : lieKernel p.torus.toGrp k}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k} (hx : IsToralTangent ξ x)
    (hr : ∀ i, x (toralLinear k (p.rootDatum.root i)) ≠ 0) :
    lieDiscriminant k (toralVector p ξ) = x (rootDiscriminant k p.rootDatum).val := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := p.isConnectedReductive.smooth
  let W := weightSpace p.inclusion
  let A := LieAlgebra.ad k _ (toralVector p ξ)
  have he (χ : characterLattice p.torus) (v : Additive (lieKernel G k)) (hv : v ∈ W χ) :
      A v = x (toralLinear k χ) • v := by
    rw [hx]
    exact toral_bracket G p ξ χ v hv
  let R := fun i => W (p.rootDatum.root i)
  have hi := isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus p.inclusion
  have h : A.range ≤ iSup R := by
    rw [LinearMap.range_eq_map, ← hi.submodule_iSup_eq_top, Submodule.map_iSup]
    apply iSup_le
    intro χ
    by_cases hbot : W χ = ⊥
    · rw [show weightSpace p.inclusion χ = ⊥ from hbot, Submodule.map_bot]
      exact bot_le
    rintro _ ⟨v, hv, rfl⟩
    change A v ∈ _
    rw [he χ v hv]
    by_cases hz : χ = 0
    · simp [hz, toralLinear]
    obtain ⟨i, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hz, hbot⟩)
    exact (iSup R).smul_mem _ ((le_iSup R i) hv)
  change detModuloKernel A = x (∏ i, toralLinear k (p.rootDatum.root i))
  rw [map_prod]
  exact detModuloKernel_of_lines A R _ (hi.submodule_iSupIndep.comp p.rootDatum.root.injective)
    (finrank_pinnedRootWeightSpace p) h hr (fun i => he _)

theorem discriminant_coordinates {D : BasedDatum} (J : LeviCoordinates p D Set.univ)
    {ξ : lieKernel p.torus.toGrp k} {X : ToralPoint D k}
    (hx : IsToralTangent ξ (J.coordinates X)) (hr : ToralRegular X) :
    lieDiscriminant k (toralVector p ξ) = X.rootProduct := by
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite D.I
  rw [discriminant_toral G p hx (J.regular hr)]
  change J.coordinates X (∏ i, toralLinear k (p.rootDatum.root i)) = ∏ i, X (D.datum.root i)
  rw [map_prod]
  refine Fintype.prod_equiv (J.index.trans (Equiv.Set.univ D.I)) _ _ fun i => ?_
  rw [← J.root, J.coordinates_apply]
  rfl

end GeometricLie

end Langlands.Endoscopy.Weighted
