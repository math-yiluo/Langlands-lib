import Langlands.Endoscopy.LieKernel.RegularGeneric
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.Geometry.Building.RootPointLieFieldExtension
import Langlands.GroupScheme.Lie.TorusElementCentralizer
import Langlands.GroupScheme.Torus.WeightDecomposition

/-! # Scalar extension of tangent centralizers -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped TensorProduct Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.RegularGenericCentralizer

section ScalarExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

private local instance baseChangedAffine {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 13000 in
/-- Extension of scalars of tangent vectors preserves brackets. -/
theorem schemeScalarExtension_lie_one_tmul (x y : Additive (lieKernel G k)) :
    ⁅schemeScalarExtension (K := K) G (1 ⊗ₜ[k] x),
        schemeScalarExtension (K := K) G (1 ⊗ₜ[k] y)⁆ =
      schemeScalarExtension (K := K) G (1 ⊗ₜ[k] ⁅x, y⁆) := by
  rw [schemeScalarExtension_one_tmul, schemeScalarExtension_one_tmul,
    schemeScalarExtension_one_tmul]
  exact (Weighted.ContractedAdNilpotence.kernelFieldExtension_lie (K := K) x y).symm

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem one_tmul_smul {M : Type*} [AddCommGroup M] [Module k M] (c : K) (y : M) :
    c ⊗ₜ[k] y = c • ((1 : K) ⊗ₜ[k] y) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Under the scalar extension `K ⊗ g ≃ Lie G_K(K)`, the base change of `ad x` is `ad` of the
extended vector. -/
theorem schemeScalarExtension_lTensor_ad (x : Additive (lieKernel G k))
    (z : K ⊗[k] Additive (lieKernel G k)) :
    schemeScalarExtension (K := K) G ((LieAlgebra.ad k (Additive (lieKernel G k)) x).lTensor K z) =
      ⁅schemeScalarExtension (K := K) G (1 ⊗ₜ[k] x), schemeScalarExtension (K := K) G z⁆ := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.lTensor_tmul, LieAlgebra.ad_apply, one_tmul_smul c ⁅x, y⁆, one_tmul_smul c y,
      map_smul, map_smul, lie_smul, schemeScalarExtension_lie_one_tmul]
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, lie_add]

/-- A vector of `Lie G_K(K)` that commutes with the extension of `x` lies in every `K`-subspace
containing the extensions of the vectors of `g` commuting with `x`: the tangent centralizer
commutes with flat scalar extension. -/
theorem mem_of_lie_schemeScalarExtension_eq_zero (x : Additive (lieKernel G k))
    (W : Submodule K (Additive (lieKernel G_K K)))
    (hW : ∀ y : Additive (lieKernel G k), ⁅x, y⁆ = 0 →
      schemeScalarExtension (K := K) G (1 ⊗ₜ[k] y) ∈ W)
    {w : Additive (lieKernel G_K K)}
    (hw : ⁅schemeScalarExtension (K := K) G (1 ⊗ₜ[k] x), w⁆ = 0) : w ∈ W := by
  let A := LieAlgebra.ad k (Additive (lieKernel G k)) x
  have hrange : ∀ u : K ⊗[k] LinearMap.ker A,
      schemeScalarExtension (K := K) G ((LinearMap.ker A).subtype.lTensor K u) ∈ W := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul c y =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, one_tmul_smul c y.1, map_smul]
      exact W.smul_mem c (hW y (LinearMap.mem_ker.mp y.2))
    | add u₁ u₂ h₁ h₂ => rw [map_add, map_add]; exact W.add_mem h₁ h₂
  obtain ⟨z, rfl⟩ := (schemeScalarExtension (K := K) G).surjective w
  have hz : A.lTensor K z = 0 := by
    apply (schemeScalarExtension (K := K) G).injective
    rw [schemeScalarExtension_lTensor_ad, hw, map_zero]
  obtain ⟨u, hu⟩ := (Module.Flat.lTensor_exact K (LinearMap.exact_subtype_ker_map A) z).mp hz
  rw [← hu]
  exact hrange u

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 13000 in
set_option maxHeartbeats 2000000 in
/-- If every vector of `g` commuting with `x` comes from `Lie T`, then every vector of
`Lie G_K(K)` commuting with the extension of `x` has weight zero for the extended torus
`T_K → G_K`. -/
theorem mem_weightSpace_zero_of_lie_eq_zero
    {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom S.X.hom]
    [LocallyOfFiniteType S.X.hom] (t : S.toGrp ⟶ G) (x : Additive (lieKernel G k))
    (hker : elementCentralizerLie G x.toMul ≤ LinearMap.range (targetMapLinear t k))
    {w : Additive (lieKernel G_K K)}
    (hw : ⁅schemeScalarExtension (K := K) G (1 ⊗ₜ[k] x), w⁆ = 0) :
    w ∈ weightSpace (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map t) 0 := by
  refine mem_of_lie_schemeScalarExtension_eq_zero x _ (fun y hy => ?_) hw
  obtain ⟨u, rfl⟩ := hker (mem_elementCentralizerLie_of_lie_eq_zero G x y hy)
  have h := Lie.schemeScalarExtension_target (K := K) t u
  have h1 := range_le_elementCentralizer_target
    (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map t)
    (schemeScalarExtension (K := K) S.toGrp (1 ⊗ₜ[k] u)).toMul
  have h2 := (range_le_elementCentralizer_iff_weightSpace_zero _ _).mp h1
  rw [h]
  exact h2

end ScalarExtension

section WeightSpaces

variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]

/-- For a split torus, a vector of weight zero and of weight `χ ≠ 0` vanishes. -/
theorem eq_zero_of_mem_weightSpace_zero {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ H) {χ : characterLattice T} (hχ : χ ≠ 0)
    {w : Additive (lieKernel H k)} (h0 : w ∈ weightSpace i 0) (hχw : w ∈ weightSpace i χ) :
    w = 0 := by
  classical
  exact Submodule.disjoint_def.mp
    ((isInternal_weightSpace_of_isSplitTorus k H T hT i).submodule_iSupIndep.pairwiseDisjoint
      (Ne.symm hχ)) w h0 hχw

end WeightSpaces

section NonvanishingRoots

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

private local instance baseChangedAffine' {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 13000 in
/-- If the tangent centralizer of `x` is the image of `Lie T`, and `T_K` is split, then the
extension of `x` kills no nonzero vector of a nonzero weight of `T_K`: no root of `T_K`
vanishes on `x`. -/
theorem eq_zero_of_mem_weightSpace_of_lie_eq_zero
    {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom S.X.hom]
    [LocallyOfFiniteType S.X.hom] (t : S.toGrp ⟶ G)
    (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj S).toGrp)
    (x : Additive (lieKernel G k))
    (hker : elementCentralizerLie G x.toMul ≤ LinearMap.range (targetMapLinear t k))
    {χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)}
    (hχ : χ ≠ 0) {w : Additive (lieKernel G_K K)}
    (hwχ : w ∈ weightSpace (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map t) χ)
    (hw : ⁅schemeScalarExtension (K := K) G (1 ⊗ₜ[k] x), w⁆ = 0) : w = 0 :=
  eq_zero_of_mem_weightSpace_zero hS _ hχ (mem_weightSpace_zero_of_lie_eq_zero t x hker hw) hwχ

end NonvanishingRoots

end Langlands.Endoscopy.LieKernel.RegularGenericCentralizer
