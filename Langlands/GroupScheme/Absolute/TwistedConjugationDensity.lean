import Langlands.GroupScheme.Absolute.TwistedConjugationClosedImage
import Langlands.GroupScheme.Absolute.BorelPointContainmentTangent
import Langlands.GroupScheme.Absolute.BorelPointContainmentWeights
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Lie.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Density of a twisted conjugation map from a tangent computation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace TwistedConjugation

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.TangentSmoothness

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- **Tangent criterion for the twisted conjugation map.** Let `j : H ⟶ G`, `σ` an
endomorphism of `G`, and `z₀` a rational point of `H` with image `g₀ = j(z₀)`. If every Lie
vector `W` of `G` has the form `Ad(g₀⁻¹) X · dj(ξ) · dσ(X)⁻¹` for Lie vectors `X` of `G` and
`ξ` of `H`, then `(x, h) ↦ x j(h) σ(x)⁻¹` is surjective on rational tangent vectors at
`(1, z₀)`. -/
theorem isTangentSurjectiveAt_twistedConjugation {G H : GroupScheme (Spec (CommRingCat.of k))}
    (j : H ⟶ G) (σ : G ⟶ G) (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (h : ∀ W : lieKernel G k, ∃ (X : lieKernel G k) (ξ : lieKernel H k),
      lieKernelConjugation G (G.constantPoint (z₀ ≫ j.hom.hom)
          ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k))))⁻¹ X *
        Lie.targetMap j k ξ * (Lie.targetMap σ k X)⁻¹ = W) :
    IsTangentSurjectiveAt (G.X ⊗ H.X).hom G.X.hom (twistedConjugation j σ).left
      (lift 1 z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X ⊗ H.X).left := by
  rintro t ⟨ht₁, ht₂⟩
  let D := (algSpec (CommRingCat.of k)).obj
    (op (CommAlgCat.of (CommRingCat.of k) (DualNumber k)))
  let T : D ⟶ G.X := Over.homMk t ht₁
  let a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ D :=
    Over.homMk (dualNumberAugmentation k) dualNumberAugmentation_comp_dualNumberProjection
  let g₀ := z₀ ≫ j.hom.hom
  have hT : a ≫ T = g₀ := by
    apply Over.OverMorphism.ext
    refine ht₂.trans ?_
    change (lift 1 z₀ ≫ twistedConjugation j σ).left = g₀.left
    rw [lift_twistedConjugation, one_mul, MonObj.one_comp, inv_one, mul_one]
  let C := G.constantPoint g₀ D
  have hC : a ≫ C = g₀ := by
    rw [constantPoint_naturality, constantPoint_self]
  let w : D ⟶ G.X := C⁻¹ * T
  have hw : a ≫ w = 1 := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, hC, hT, inv_mul_cancel]
  let W : lieKernel G k := (Lie.kernelTangentEquiv G).symm ⟨w.left, Over.w w, by
    have e := congrArg (fun f => f.left) hw
    exact e⟩
  have hW : W.val = w := Over.OverMorphism.ext rfl
  obtain ⟨X, ξ, hXξ⟩ := h W
  have hX : a ≫ X.val = 1 :=
    Over.OverMorphism.ext (Lie.kernelTangentEquiv G X).property.2
  have hξ : a ≫ ξ.val = 1 :=
    Over.OverMorphism.ext (Lie.kernelTangentEquiv H ξ).property.2
  let s : D ⟶ G.X ⊗ H.X := lift X.val (H.constantPoint z₀ D * ξ.val)
  have hs₁ : a ≫ s = lift 1 z₀ := by
    rw [comp_lift, MonObj.comp_mul, hX, hξ, constantPoint_naturality, constantPoint_self,
      mul_one]
  have hconst : Lie.constant G (G.constantPoint g₀
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k)))) = C :=
    G.constantPoint_naturality g₀ _
  have hval := congrArg Subtype.val hXξ
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, lieKernelConjugation_val, map_inv,
    hW] at hval
  change (Lie.constant G (G.constantPoint g₀ _))⁻¹ * X.val *
    (Lie.constant G (G.constantPoint g₀ _))⁻¹⁻¹ * (Lie.targetMap j k ξ).val *
      (X.val ≫ σ.hom.hom)⁻¹ = w at hval
  rw [hconst] at hval
  have hs₂ : s ≫ twistedConjugation j σ = T := by
    rw [lift_twistedConjugation, MonObj.mul_comp, constantPoint_comp]
    change X.val * (C * (Lie.targetMap j k ξ).val) * (X.val ≫ σ.hom.hom)⁻¹ = T
    calc X.val * (C * (Lie.targetMap j k ξ).val) * (X.val ≫ σ.hom.hom)⁻¹
        = C * (C⁻¹ * X.val * C⁻¹⁻¹ * (Lie.targetMap j k ξ).val * (X.val ≫ σ.hom.hom)⁻¹) := by
          group
      _ = C * (C⁻¹ * T) := by rw [hval]
      _ = T := by group
  exact ⟨s.left, ⟨Over.w s, congrArg CommaMorphism.left hs₁⟩, congrArg CommaMorphism.left hs₂⟩

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Solving `A x - f x + y = w` on a graded space.** Let `V` be finite-dimensional with
subspaces `p n` spanning `V`, `A` acting on `p n` by the scalar `c n`, and `f` preserving each
`p n`. If no `c n` with `n ≠ 0` and `p n ≠ 0` is an eigenvalue of `f`, then every `w ∈ V` is
`A x - f x + y` with `y ∈ p 0`. -/
theorem exists_sub_add_eq [FiniteDimensional K V] (p : ℤ → Submodule K V)
    (hp : ⨆ n, p n = ⊤) (A f : Module.End K V) (c : ℤ → K)
    (hA : ∀ n, ∀ v ∈ p n, A v = c n • v) (hf : ∀ n, ∀ v ∈ p n, f v ∈ p n)
    (hc : ∀ n, n ≠ 0 → p n ≠ ⊥ → ¬ f.HasEigenvalue (c n)) (w : V) :
    ∃ x, ∃ y ∈ p 0, A x - f x + y = w := by
  have hw : w ∈ ⨆ n, p n := hp ▸ Submodule.mem_top
  refine Submodule.iSup_induction p (motive := fun w => ∃ x, ∃ y ∈ p 0, A x - f x + y = w)
    hw ?_ ?_ ?_
  · intro n v hv
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, v, hv, by simp⟩
    by_cases hb : p n = ⊥
    · have hv0 : v = 0 := by
        rw [hb] at hv
        exact (Submodule.mem_bot K).1 hv
      exact ⟨0, 0, Submodule.zero_mem _, by simp [hv0]⟩
    let g : p n →ₗ[K] p n := (c n • LinearMap.id - f).restrict (fun v hv =>
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (hf n v hv))
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hx' : c n • (x : V) - f x = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      by_contra hx0
      apply hc n hn hb
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := (x : V)) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        exact (sub_eq_zero.1 hx').symm
      · exact fun h => hx0 (Subtype.ext h)
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨v, hv⟩
    refine ⟨x, 0, Submodule.zero_mem _, ?_⟩
    have hx' : c n • (x : V) - f x = v := congrArg Subtype.val hx
    rw [add_zero, hA n x x.2, hx']
  · exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  · rintro _ _ ⟨x₁, y₁, hy₁, rfl⟩ ⟨x₂, y₂, hy₂, rfl⟩
    refine ⟨x₁ + x₂, y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, ?_⟩
    simp only [map_add]
    abel

end LinearAlgebra

/-- Over an infinite field, for finitely many nonzero exponents `n` and finitely many values
`e`, some unit `c₀` has `c₀ ^ n ≠ e` for all of them. -/
theorem exists_unit_zpow_notMem [Infinite k] {S : Set ℤ} (hS : S.Finite) {E : Set k}
    (hE : E.Finite) : ∃ c₀ : kˣ, ∀ n ∈ S, n ≠ 0 → ((c₀ ^ n : kˣ) : k) ∉ E := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (α := k)
    (hS.toFinset.biUnion (fun n => hE.toFinset.biUnion (fun e =>
      (Polynomial.nthRoots n.natAbs e).toFinset ∪
        (Polynomial.nthRoots n.natAbs e⁻¹).toFinset)) ∪ {0})
  have hx0 : x ≠ 0 := fun h => hx (Finset.mem_union_right _ (Finset.mem_singleton.2 h))
  refine ⟨Units.mk0 x hx0, fun n hn hn0 he => hx (Finset.mem_union_left _ ?_)⟩
  refine Finset.mem_biUnion.2 ⟨n, hS.mem_toFinset.2 hn, Finset.mem_biUnion.2
    ⟨_, hE.mem_toFinset.2 he, ?_⟩⟩
  have hpos : 0 < n.natAbs := Int.natAbs_pos.2 hn0
  rcases Int.natAbs_eq n with h₁ | h₁
  · refine Finset.mem_union_left _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hpos]
    conv_rhs => rw [h₁]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  · refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hpos]
    conv_rhs => rw [h₁]
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, inv_inv]

set_option maxHeartbeats 400000 in
/-- **Density of twisted conjugation.** Let `G` be a smooth connected affine group over an
algebraically closed field, `j : H ⟶ G` a homomorphism from a smooth affine group, `σ` an
endomorphism of `G` and `χ` a cocharacter of `H`. Suppose that `dσ` preserves every weight space
of `j ∘ χ` on `Lie(G)` and that the zero weight space lies in `dj(Lie(H))`. Then the twisted
conjugation map `G × H ⟶ G`, `(x, h) ↦ x j(h) σ(x)⁻¹`, has dense range. -/
theorem denseRange_twistedConjugation [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (j : H ⟶ G) (σ : G ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (hσ : ∀ (n : ℤ) (X : Additive (lieKernel G k)),
      X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ n) →
        Lie.targetMapLinear σ k X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ n))
    (h0 : weightSpace (χ ≫ j) (Gm.powerHom _ 0) ≤ LinearMap.range (Lie.targetMapLinear j k)) :
    DenseRange (twistedConjugation j σ).left := by
  classical
  let P := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) k))
  have hP : P.hom = 𝟙 _ := by
    simp [P, algSpec_obj_hom, Algebra.algebraMap_self]
    rfl
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P :=
    Over.homMk (𝟙 _) (by rw [hP]; rfl)
  have hconst : ∀ y : P ⟶ G.X, G.constantPoint (e ≫ y) P = y := by
    intro y
    unfold constantPoint
    rw [← Category.assoc]
    convert Category.id_comp y
    apply Over.OverMorphism.ext
    simp [e, hP]
  let χG := χ ≫ j
  let p : ℤ → Submodule k (Additive (lieKernel G k)) := fun n => weightSpace χG (Gm.powerHom _ n)
  let f : Module.End k (Additive (lieKernel G k)) := Lie.targetMapLinear σ k
  have hS : {n : ℤ | p n ≠ ⊥}.Finite :=
    (IsSplitTorus.finite_weightSupport χG isSplitTorus_gm).preimage
      (Gm.powerHom_injective k).injOn
  obtain ⟨c₀, hc₀⟩ := exists_unit_zpow_notMem (k := k) hS (Module.End.finite_hasEigenvalue f)
  let u : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k :=
    (Gm.affinePointsEquiv (R := CommRingCat.of k) P.hom).symm c₀
  have hu : ∀ n : ℤ, Lie.characterValue (Gm.powerHom _ n) u = c₀ ^ n := by
    intro n
    rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    erw [MulEquiv.apply_symm_apply]
  have hid : ∀ y : Additive (lieKernel G k),
      lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) y = y := fun y => by
    apply Additive.toMul.injective
    change lieKernelMap G (AlgHom.id (CommRingCat.of k) k) _ = _
    exact lieKernelMap_id G _
  have hp : ⨆ n, p n = ⊤ := by
    refine eq_top_iff.2 fun W _ => ?_
    rw [← DynamicLie.weightCoeffs_sum k G χG W]
    exact Submodule.finsuppSum_mem _ _ _ _ fun m _ =>
      Submodule.mem_iSup_of_mem (m PUnit.unit) (DynamicLie.weightCoeffs_mem k G χG W _)
  have hA : ∀ n, ∀ v ∈ p n, adjoint G k (u ≫ χG.hom.hom) v =
      (Lie.characterValue (Gm.powerHom _ n) u : k) • v := by
    intro n v hv
    have h := (mem_weightSpace.1 hv) k u
    rwa [hid] at h
  have hc : ∀ n, n ≠ 0 → p n ≠ ⊥ →
      ¬ f.HasEigenvalue (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n) u : k) := by
    intro n hn hb
    rw [hu]
    exact hc₀ n hb hn
  let z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X := (e ≫ u⁻¹) ≫ χ.hom.hom
  have hz₀ : G.constantPoint (z₀ ≫ j.hom.hom) P = (u ≫ χG.hom.hom)⁻¹ := by
    have h : z₀ ≫ j.hom.hom = e ≫ (u ≫ χG.hom.hom)⁻¹ := by
      simp only [z₀, χG, Grp.comp_hom_hom, GrpObj.comp_inv, GrpObj.inv_comp, Category.assoc]
    rw [h, hconst]
  have : Smooth (G.X ⊗ H.X).hom := smooth_tensor _ _ inferInstance inferInstance
  have : IrreducibleSpace G.X.left := DynamicConnected.irreducibleSpace_of_smooth G
  refine denseRange_of_isTangentSurjectiveAt _ (Over.w _)
    (Over.w (lift 1 z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X ⊗ H.X))
    (isTangentSurjectiveAt_twistedConjugation j σ z₀ fun W => ?_)
  obtain ⟨x, y, hy, hxy⟩ := exists_sub_add_eq p hp (adjoint G k (u ≫ χG.hom.hom)) f
    (fun n => (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n) u : k)) hA
    hσ hc (Additive.ofMul W)
  obtain ⟨ξ, hξ⟩ := h0 hy
  refine ⟨x.toMul, ξ.toMul, ?_⟩
  rw [hz₀, inv_inv]
  have h2 := congrArg Additive.toMul hxy
  simp only [f] at h2
  rw [← hξ, toMul_add, toMul_sub, adjoint_toMul, lieKernelTargetLinear_toMul,
    lieKernelTargetLinear_toMul, toMul_ofMul] at h2
  rw [← h2, div_eq_mul_inv, mul_right_comm]

end TwistedConjugation

end Langlands.GroupScheme
