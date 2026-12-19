import Langlands.GroupScheme.Lie.TorusAdjointWeights
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof

/-! # Central tangent vectors in odd characteristic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

section Projection

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  {H : LieSubalgebra k L} {I : Type*} [DecidableEq I] (W : I → Submodule k L)

/-- An element killed by a toral subalgebra has no component with nonzero
infinitesimal weight. Only nonvanishing on the other nontrivial summands is needed. -/
private theorem mem_of_central (d : DirectSum.IsInternal W) (w : I → H → k)
    (hw : ∀ a (z : L), z ∈ W a → ∀ Y : H, ⁅(Y : L), z⁆ = w a Y • z)
    (a : I) (hn : ∀ b, a ≠ b → W b ≠ ⊥ → ∃ Y : H, w b Y ≠ 0)
    (x : L) (hx : ∀ z : L, ⁅z, x⁆ = 0) : x ∈ W a := by
  let _ := d.chooseDecomposition
  let y := DirectSum.decompose W x a
  suffices x = (y : L) from this ▸ y.property
  apply (DirectSum.decomposeLinearEquiv W).injective
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  apply DirectSum.ext_component k
  intro b
  change DirectSum.decompose W x b =
    DirectSum.component k I (fun c => W c) b (DirectSum.lof k I (fun c => W c) a y)
  by_cases hab : a = b
  · subst b
    exact (DirectSum.component.lof_self (M := fun c => ↥(W c)) k a y).symm
  rw [DirectSum.component.of, dite_eq_right hab]
  by_cases hb : W b = ⊥
  · apply Subtype.ext
    have h := (DirectSum.decompose W x b).property
    exact (Submodule.mem_bot k).mp (hb.le h)
  obtain ⟨Y, hY⟩ := hn b hab hb
  let p := (DirectSum.component k I (fun c => W c) b).comp
    (DirectSum.decomposeLinearEquiv W).toLinearMap
  have hm : p.comp (LieModule.toEnd k H L Y) = w b Y • p := by
    apply DirectSum.decompose_lhom_ext W
    intro c
    apply LinearMap.ext
    intro z
    change p ⁅(Y : L), (z : L)⁆ = w b Y • p z
    rw [hw c z z.property Y, map_smul]
    by_cases hcb : c = b
    · subst c
      rfl
    · have hz : p (z : L) = 0 := by
        change DirectSum.component k I (fun c => W c) b
          (DirectSum.decomposeLinearEquiv W (z : L)) = 0
        rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.of, dite_eq_right hcb]
      rw [hz, smul_zero, smul_zero]
  have he : p ⁅(Y : L), x⁆ = w b Y • p x := LinearMap.congr_fun hm x
  rw [hx, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hY

end Projection

/-- A central Lie element of a connected reductive group over an algebraically closed
field of characteristic different from two acts semisimply in every representation. -/
theorem semisimple_of_central {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (x : Additive (lieKernel G k))
    (hx : ∀ z : Additive (lieKernel G k), ⁅z, x⁆ = 0) : IsSemisimpleElement G x.toMul := by
  classical
  have := hG.smooth
  obtain ⟨T, i, hi⟩ := TorusExistence.exists_isMaximalTorus G
  have hT : IsSplitTorus T.toGrp := hi.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have := hT.isAffineHom
  have := hi.2.1.mono_overHom
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence k G hG T hT i hi
  have hx₀ : x ∈ weightSpace i 0 := by
    refine mem_of_central (H := LieHom.range (targetMapLieHom i k)) (weightSpace i) (isInternal_weightSpace_of_isSplitTorus k G T hT i)
      (torusWeightDifferential i) (fun χ z hz => (LieModule.mem_weightSpace _ _).mp
        (mem_adjointWeightSpace_of_mem_torusWeightSpace i hz)) 0 ?_ x hx
    intro χ hχ hne
    have hr : χ ∈ roots i := ⟨Ne.symm hχ, hne⟩
    rw [← hP.2.1] at hr
    obtain ⟨j, rfl⟩ := hr
    refine ⟨⟨targetMapLinear i k (Additive.ofMul (cocharacterTangent (P.coroot j))),
      ⟨_, rfl⟩⟩, ?_⟩
    rw [torusWeightDifferential_cocharacter, ← hP.1, P.root_coroot_two]
    simpa only [Int.cast_ofNat] using h2
  obtain ⟨y, hy⟩ := zeroWeightMap_surjective_of_selfCentralizing i
    (maximalTorusCentralizer k G hG T i hi) ⟨x, hx₀⟩
  have he : targetMap i k y.toMul = x.toMul := congrArg (fun z => z.val.toMul) hy
  rw [← he]
  exact (isSemisimpleElement_of_isSplitTorus hT y.toMul).map i

end Langlands.Endoscopy.Weighted.IntegralExponential
