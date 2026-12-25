import Langlands.Stabilization.Local.Weighted.Expansions.RhoLaws
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof

/-! # Computing and projecting the orbital coefficients

Proof of `RhoLawsStatement`: the values of `rhoJ` and `inverseRhoJ` on the
orbital basis and against tests, their projection under an inclusion of
restriction images (Mœglin–Waldspurger, vol. 1, II.3.1 lemma, p. 279, and
II.3.2(i), p. 280), and the rank-zero normalization II.3.2(6), p. 282. -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s w'

/-- If every restricted test `r f` is also some `r' g`, a distribution killing
all `r' g` kills all `r f`: the annihilator for `r'` lies in that for `r`. -/
lemma orbitalAnn_le {A : Tests.{u,v}} (L : Filter A.Index)
    {T : Type w} [AddCommGroup T] [Module ℂ T] {r : T →ₗ[ℂ] A.Q}
    {T' : Type w'} [AddCommGroup T'] [Module ℂ T'] {r' : T' →ₗ[ℂ] A.Q}
    (hr : LinearMap.range r ≤ LinearMap.range r') :
    orbitalAnn L r' ≤ orbitalAnn L r := by
  intro δ hδ
  change (orbitalTest L r').flip δ = 0 at hδ
  change (orbitalTest L r).flip δ = 0
  ext f
  obtain ⟨g,hg⟩ := hr (LinearMap.mem_range_self r f)
  change δ.val (r f) = 0
  rw [← hg]
  exact DFunLike.congr_fun hδ g

/-- The germ of a class sum lies in the germ space `U F S n J`. -/
lemma classGerm_mem (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
    (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) (b : Finset (I → ℤ) → ℝ) :
    germ F I (classSum F S n J b) ∈ U F S n J :=
  ⟨_,classSum_mem F S n J b,rfl⟩

/-- Values of the orbital coefficients on the basis and against tests. -/
theorem rhoEvaluation : RhoEvaluationStatement.{u,v,w,z,s} := by
  intro A L T _ _ r ι B F _ _ _ _ I _ S n J b
  refine ⟨fun i => classGerm_mem F S n J (b i), fun i => ?_⟩
  have he : rhoJ L r B F S n J b (fun i => classGerm_mem F S n J (b i)) (B i) =
      (⟨_,classGerm_mem F S n J (b i)⟩ : U F S n J) ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i) := by
    rw [rhoJ, Module.Basis.constr_basis]
  refine ⟨he,fun f => ⟨?_,?_⟩⟩
  · rw [he]
    rfl
  · rw [inverseRhoJ, LinearMap.smul_apply, he]
    unfold orbitalAnn
    rw [map_smul, LinearMap.smul_apply, inverseClassSum, map_smul]
    exact smul_comm ((-1 : ℂ)^n) ((B i).val (r f)) (germ F I (classSum F S n J (b i)))

/-- Projection of the coefficients for the smaller system onto those for the
larger one, in both sign conventions. -/
theorem rhoClassProjection : RhoClassProjectionStatement.{u,v,w,z,s,w'} := by
  intro A L T _ _ r T' _ _ r' hr ι B F _ _ _ _ I _ S n J b b' hbb hb hb'
  have hu : U F (rootsIn S J) n J = U F S n J := by
    rw [U, representatives_rootsIn F S n (le_refl J)]
    rfl
  have he (i) : classSum F (rootsIn S J) n J (b' i) = classSum F S n J (b i) := by
    rw [classSum, basesIn_restrict S n (le_refl J), classSum]
    exact Finset.sum_congr rfl fun C hC => by rw [hbb i C hC]
  refine ⟨hu, orbitalAnn_le L hr, ?_⟩
  intro π
  have hp : π ∘ₗ rhoJ L r' B F (rootsIn S J) n J b' hb' = rhoJ L r B F S n J b hb := by
    apply B.ext
    intro i
    rw [LinearMap.comp_apply, rhoJ, Module.Basis.constr_basis, rhoJ, Module.Basis.constr_basis]
    dsimp only [π]
    rw [TensorProduct.map_tmul]
    refine congrArg (fun u : U F S n J => u ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i)) ?_
    exact Subtype.ext (congrArg (germ F I) (he i))
  refine ⟨hp, ?_⟩
  apply LinearMap.ext
  intro δ
  simp only [inverseRhoJ, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (((-1 : ℂ)^n) • ·) (DFunLike.congr_fun hp δ)

/-- In rank zero with identity restriction the coefficient is `γ ↦ 1 ⊗ γ̄`. -/
theorem rhoEmpty : RhoEmptyStatement.{u,v,z,s} := by
  intro A L ι B F _ _ _ _ I _ S b hb0 hb r
  have hu : 1 ∈ U F S 0 ⊥ := by
    rw [U_zero]
    exact Submodule.subset_span rfl
  refine ⟨eq_bot_iff.mpr ?_, hu, ?_⟩
  · intro δ hδ
    change (orbitalTest L r).flip δ = 0 at hδ
    change δ = 0
    exact Subtype.ext (LinearMap.ext fun f => DFunLike.congr_fun hδ f)
  let d := (TensorProduct.mk ℂ (U F S 0 ⊥) _ ⟨1,hu⟩) ∘ₗ (orbitalAnn L r).mkQ
  suffices h : rhoJ L r B F S 0 ⊥ b hb = d from fun γ => DFunLike.congr_fun h γ
  apply B.ext
  intro i
  rw [rhoJ, Module.Basis.constr_basis]
  refine congrArg (fun u : U F S 0 ⊥ => u ⊗ₜ[ℂ] (orbitalAnn L r).mkQ (B i)) ?_
  apply Subtype.ext
  change germ F I (classSum F S 0 ⊥ (b i)) = 1
  have he : classSum F S 0 ⊥ (b i) = 1 := by
    rw [classSum, basesIn_zero S, Finset.sum_singleton, hb0]
    ext t
    simp [basisProduct]
  rw [he]
  rfl

/-- The evaluation, projection and empty-class laws of the orbital coefficients. -/
theorem rhoLaws : RhoLawsStatement.{u,v,w,z,s,w'} :=
  ⟨rhoEvaluation, rhoClassProjection, rhoEmpty⟩

end Langlands.Stabilization.Local.Weighted.Expansions
