import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.KFiniteDual
import Langlands.Representation.Archimedean.GKModule

/-!
# Vectors of admissible `(𝔤_ℂ, K)`-modules are `Z(𝔤_ℂ)`-finite

For a linear real reductive group `R` with `K = R.maximalCompact`, an admissible
`(𝔤_ℂ, K)`-module `(ρ, π)` such that `Ad(k)` fixes the centre `Z(𝔤_ℂ)` of the enveloping
algebra for every `k ∈ K`, every vector `v` is `Z(𝔤_ℂ)`-finite in the sense of
`IsEnvelopingCenterFinite` (`isEnvelopingCenterFinite_of_admissible`): the centre commutes with
`K`, so it maps the finite-dimensional `K`-span of `v` by `K`-intertwiners, and these form a
finite-dimensional space by admissibility. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The adjoint action of `K` in the Harish-Chandra pair of `R` is the complexified adjoint
action of `G` restricted to `K`. -/
theorem pairAdjoint_eq_complexAdjoint (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.pairAdjoint k x = R.complexAdjoint (k : G) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {V : Type w} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ R.maximalCompact V}
  {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The linear automorphism `ρ(k)`. -/
def repEquiv (ρ : Representation ℂ R.maximalCompact V) (k : R.maximalCompact) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (ρ k) (ρ k⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

/-- For a `(𝔤_ℂ, K)`-module, `ρ(k) π(u) = π(Ad(k) u) ρ(k)` on the enveloping algebra. -/
theorem rep_lift_eq (hGK : R.IsGKModule ρ π) (k : R.maximalCompact)
    (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (w : V) :
    ρ k (UniversalEnvelopingAlgebra.lift ℂ π u w) =
      UniversalEnvelopingAlgebra.lift ℂ π (R.envelopingAdjoint (k : G) u) (ρ k w) := by
  let e := repEquiv R ρ k
  let A : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra →ₐ[ℂ] Module.End ℂ V :=
    (e.conjAlgEquiv ℂ).toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ π)
  let B : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra →ₐ[ℂ] Module.End ℂ V :=
    (UniversalEnvelopingAlgebra.lift ℂ π).comp (R.envelopingAdjoint (k : G)).toAlgHom
  have hAB : A = B := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x v
    change ρ k (UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ x)
        (ρ k⁻¹ v)) =
      UniversalEnvelopingAlgebra.lift ℂ π
        (R.envelopingAdjoint (k : G) (UniversalEnvelopingAlgebra.ι ℂ x)) v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, RealReductiveGroup.envelopingAdjoint_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, hGK.2.2.2 k x, ← pairAdjoint_eq_complexAdjoint]
    rw [← Module.End.mul_apply (ρ k), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rfl
  have h := congrArg (fun T : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra →ₐ[ℂ]
    Module.End ℂ V => T u (ρ k w)) hAB
  change ρ k (UniversalEnvelopingAlgebra.lift ℂ π u (ρ k⁻¹ (ρ k w))) = _ at h
  rw [← Module.End.mul_apply (ρ k⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] at h
  exact h

/-- Every vector of an admissible `(𝔤_ℂ, K)`-module on which `Ad(K)` fixes the centre of the
enveloping algebra is `Z(𝔤_ℂ)`-finite. -/
theorem isEnvelopingCenterFinite_of_admissible (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hZ : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z)
    (v : V) : IsEnvelopingCenterFinite R π v := by
  let W := FiniteVectors.orbitSubrepresentation ρ v
  have : FiniteDimensional ℂ W.toSubmodule := hGK.1 v
  let b := Module.finBasis ℂ W.toSubmodule
  have hτ : Continuous (KFiniteDual.subMatrix W) := KFiniteDual.continuous_subMatrix hGK.2.1 W
  let H := Langlands.Archimedean.gkIntertwiners ρ _ (KFiniteDual.subMatrix W)
  have : FiniteDimensional ℂ H := hadm _ _ hτ
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_)
    (S₂ := LinearMap.range (KFiniteDual.evalSum H))
  rintro _ ⟨z, rfl⟩
  let T := (UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ
    R.complexLieAlgebra)).comp (W.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap)
  have hT : T ∈ H := by
    intro k x
    change UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ
        R.complexLieAlgebra) ((b.equivFun.symm (KFiniteDual.coordRep W k x) : W.toSubmodule) : V) =
      ρ k (UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ
        R.complexLieAlgebra) ((b.equivFun.symm x : W.toSubmodule) : V))
    rw [KFiniteDual.equivFun_symm_coordRep, rep_lift_eq R hGK, hZ k z z.2]
    rfl
  let u : W.toSubmodule := ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩
  have hm := KFiniteDual.apply_mem_range_evalSum H hT (b.equivFun u)
  change UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ
      R.complexLieAlgebra) ((b.equivFun.symm (b.equivFun u) : W.toSubmodule) : V) ∈ _ at hm
  simp only [LinearEquiv.symm_apply_apply] at hm
  exact hm

end Langlands.RealReductive
