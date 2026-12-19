import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # A Galois-fixed basis of the Lie algebra after a change of base field

For an affine group scheme `G` locally of finite type over a field `k` and any field extension
`K / k`, the Lie algebra of `G_K` has a `K`-basis whose vectors are fixed by the semilinear
Galois maps `Lie.baseChangeGaloisEquiv k K G σ`. Consequently a `K`-line of this Lie algebra
carried into itself by the Galois maps of a set of automorphisms contains a nonzero vector
fixed by all of them; no finiteness of `K / k` is needed. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

namespace Langlands.GroupScheme

namespace Lie

section FixedBasis

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj
  (GroupScheme.baseChange (algebraBaseMap k K)) G

local instance instIsAffineHomBaseChange_fixedBasis : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- The `K`-basis of the Lie algebra of `G_K` obtained by changing the coefficients of a
chosen `k`-basis of the Lie algebra of `G`. -/
def baseChangeFixedBasis :
    Module.Basis (Module.Free.ChooseBasisIndex k (Additive (lieKernel G k))) K
      (Additive (lieKernel G_K K)) :=
  (kernelBaseChangeBasis G K (Module.Free.chooseBasis k (Additive (lieKernel G k)))).map
    (kernelBaseChangeLinearEquiv k K G K).symm

/-- Every vector of the basis `baseChangeFixedBasis` is fixed by the semilinear Galois maps. -/
theorem baseChangeGaloisEquiv_baseChangeFixedBasis (σ : K ≃ₐ[k] K)
    (i : Module.Free.ChooseBasisIndex k (Additive (lieKernel G k))) :
    baseChangeGaloisEquiv k K G σ (baseChangeFixedBasis k K G i) =
      baseChangeFixedBasis k K G i := by
  simp only [baseChangeFixedBasis, Module.Basis.map_apply, baseChangeGaloisEquiv_apply,
    LinearEquiv.apply_symm_apply, kernelBaseChangeBasis_apply]
  rw [← kernelCoefficientMap_comp]
  have h : σ.toAlgHom.comp (Algebra.ofId k K) = Algebra.ofId k K := Subsingleton.elim _ _
  rw [h]

set_option synthInstance.maxHeartbeats 200000 in
/-- The coordinates in `baseChangeFixedBasis` of a Galois-transported vector are the
Galois-transported coordinates. -/
theorem baseChangeFixedBasis_repr_baseChangeGaloisEquiv (σ : K ≃ₐ[k] K)
    (x : Additive (lieKernel G_K K))
    (i : Module.Free.ChooseBasisIndex k (Additive (lieKernel G k))) :
    (baseChangeFixedBasis k K G).repr (baseChangeGaloisEquiv k K G σ x) i =
      σ ((baseChangeFixedBasis k K G).repr x i) := by
  have hσ : baseChangeGaloisEquiv k K G σ x =
      Finsupp.linearCombination K (baseChangeFixedBasis k K G)
        (Finsupp.mapRange σ (map_zero σ) ((baseChangeFixedBasis k K G).repr x)) := by
    conv_lhs => rw [← (baseChangeFixedBasis k K G).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum_mapRange_index (h := fun j (a : K) => a • baseChangeFixedBasis k K G j)
      (fun j => zero_smul K (baseChangeFixedBasis k K G j))]
    apply Finsupp.sum_congr
    intro j _
    rw [LinearEquiv.map_smulₛₗ, baseChangeGaloisEquiv_baseChangeFixedBasis]
    congr 1
  exact (congrArg (fun y => (baseChangeFixedBasis k K G).repr y i) hσ).trans
    (by rw [Module.Basis.repr_linearCombination, Finsupp.mapRange_apply])

/-- A line of the Lie algebra of `G_K` that is carried into itself by the semilinear
Galois maps of a set `S` of automorphisms contains a nonzero vector fixed by all of them. -/
theorem exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one
    (W : Submodule K (Additive (lieKernel G_K K))) (hW : Module.finrank K W = 1)
    (S : Set (K ≃ₐ[k] K))
    (hS : ∀ σ ∈ S, ∀ x ∈ W, baseChangeGaloisEquiv k K G σ x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ σ ∈ S, baseChangeGaloisEquiv k K G σ x = x := by
  set B := baseChangeFixedBasis k K G
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hw' : (w : Additive (lieKernel G_K K)) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, B.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    apply hw'
    apply B.repr.injective
    ext j
    rw [h j, LinearEquiv.map_zero B.repr, Finsupp.zero_apply]
  set x : Additive (lieKernel G_K K) := (B.repr w i)⁻¹ • (w : Additive (lieKernel G_K K))
  have hxW : x ∈ W := W.smul_mem _ w.2
  have hx1 : B.repr x i = 1 := by
    simp only [x, LinearEquiv.map_smul B.repr, Finsupp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, LinearEquiv.map_zero B.repr, Finsupp.zero_apply] at hx1
    exact zero_ne_one hx1
  refine ⟨x, hxW, hx0, fun σ hσ => ?_⟩
  have hx0' : (⟨x, hxW⟩ : W) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hW hx0'
    ⟨baseChangeGaloisEquiv k K G σ x, hS σ hσ x hxW⟩
  have hc' : c • x = baseChangeGaloisEquiv k K G σ x := congrArg Subtype.val hc
  have h1 := congrArg (fun y => B.repr y i) hc'
  simp only [LinearEquiv.map_smul B.repr, Finsupp.smul_apply, smul_eq_mul, hx1, mul_one] at h1
  rw [baseChangeFixedBasis_repr_baseChangeGaloisEquiv, hx1, map_one] at h1
  rw [← hc', h1, one_smul]

end FixedBasis

end Lie

end Langlands.GroupScheme
