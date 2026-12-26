import Langlands.Stabilization.Local.Weighted.Expansions.StableImage
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The stable quotient as the kernel of restricted evaluation -/

noncomputable section

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w y z

variable {A : Tests.{u,v}} (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)
  {T : Type w} [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)

/-- The stable induction kernel is the inverse image of the ordinary one, so the
map of quotients has zero kernel. -/
lemma stableInclusion_injective : Function.Injective (stableInclusion p s r) := by
  apply LinearMap.ker_eq_bot.mp
  erw [stableInclusion, Submodule.ker_mapQ, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  change _ ≤ LinearMap.ker (stableAnn p s r).mkQ
  rw [Submodule.ker_mkQ]
  exact le_rfl

/-- Stable geometric distributions are those killing every test that vanishes
near the fibre plus a test killed by all stable rows. -/
lemma stableFibre_eq_annihilator : stableFibre p s =
    (vanishing A p ⊔ stableKernel A s).dualAnnihilator := by
  rw [Submodule.dualAnnihilator_sup_eq]
  rfl

/-- The obstruction to stable representability in the induction quotient. -/
private def restrictedEvaluation : (geometricAt A p ⧸ orbitalAnn p r) →ₗ[ℂ]
    Module.Dual ℂ ((vanishing A p ⊔ stableKernel A s).comap r) :=
  ((vanishing A p ⊔ stableKernel A s).comap r).subtype.dualMap.comp
    (evaluateQuotient (orbitalTest p r))

private lemma stable_exact : Function.Exact (stableInclusion p s r)
    (restrictedEvaluation p s r) := by
  let K := vanishing A p ⊔ stableKernel A s
  have hK : stableFibre p s = K.dualAnnihilator := stableFibre_eq_annihilator p s
  intro x
  constructor
  · induction x using Submodule.Quotient.induction_on with
    | _ δ =>
      intro hx
      have hd : δ.val ∈ (LinearMap.range r ⊓ K).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        rintro _ ⟨⟨t, rfl⟩, ht⟩
        exact LinearMap.congr_fun hx (⟨t, ht⟩ : K.comap r)
      rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hd
      obtain ⟨a, ha, b, hb, hab⟩ := hd
      rw [← hK] at hb
      let β : stableFibre p s := ⟨b, hb⟩
      refine ⟨Submodule.Quotient.mk β, ?_⟩
      change Submodule.Quotient.mk (forgetStable p s β) =
        (Submodule.Quotient.mk δ : geometricAt A p ⧸ orbitalAnn p r)
      apply (Submodule.Quotient.eq _).mpr
      apply LinearMap.mem_ker.mpr
      ext t
      change b (r t) - δ.val (r t) = 0
      rw [Submodule.mem_dualAnnihilator] at ha
      rw [← hab, LinearMap.add_apply, ha _ ⟨t, rfl⟩, zero_add, sub_self]
  · rintro ⟨y, rfl⟩
    induction y using Submodule.Quotient.induction_on with
    | _ β =>
      ext t
      have hb : β.val ∈ K.dualAnnihilator := hK.le β.property
      rw [Submodule.mem_dualAnnihilator] at hb
      exact hb _ t.property

variable (V : Type y) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma restrictedEvaluation_zero_iff (x : V ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r)) :
    (restrictedEvaluation p s r).lTensor V x = 0 ↔
    ∀ t, r t ∈ vanishing A p ⊔ stableKernel A s →
      testCoefficient V (orbitalTest p r) x t = 0 := by
  let M := (vanishing A p ⊔ stableKernel A s).comap r
  let e : V ⊗[ℂ] Module.Dual ℂ M →ₗ[ℂ] M →ₗ[ℂ] V :=
    dualTensorHom ℂ M V ∘ₗ (TensorProduct.comm ℂ V (Module.Dual ℂ M)).toLinearMap
  have he : Function.Injective e :=
    (dualTensorHom_bijective_of_finite_projective_right (R := ℂ) (M := M) (N := V)).1.comp
      (TensorProduct.comm ℂ V (Module.Dual ℂ M)).injective
  let ev : V ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r) →ₗ[ℂ] T →ₗ[ℂ] V :=
    testCoefficient V (orbitalTest p r)
  change _ ↔ ∀ t, r t ∈ vanishing A p ⊔ stableKernel A s → ev x t = 0
  have h (t : M) : e ((restrictedEvaluation p s r).lTensor V x) t = ev x t.val := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul v q => rfl
  constructor
  · intro hx t ht
    rw [← h ⟨t, ht⟩, hx, map_zero, LinearMap.zero_apply]
  · intro hx
    apply he
    ext t
    rw [h, hx t.val t.property, map_zero, LinearMap.zero_apply]

/-- The test criterion for the image of `stableCoefficient`. -/
lemma mem_stableCoefficient_range (x : V ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r)) :
    x ∈ LinearMap.range (stableCoefficient p s r V) ↔
      ∀ t, r t ∈ vanishing A p ⊔ stableKernel A s →
        testCoefficient V (orbitalTest p r) x t = 0 :=
  ((Module.Flat.lTensor_exact V (stable_exact p s r)) x).symm.trans
    (restrictedEvaluation_zero_iff p s r V x)

/-- The stable image criterion of `StableImageStatement`: injectivity, the test
criterion for the image and unique linear lifting. -/
theorem stableImage : StableImageStatement.{u,v,w,y,z} := by
  intro A p s T _ _ r
  have hi := stableInclusion_injective p s r
  refine ⟨hi, ?_⟩
  intro V _ _ _
  have hc : Function.Injective (stableCoefficient p s r V) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := V) _ hi
  have hr := mem_stableCoefficient_range p s r V
  refine ⟨hc, hr, ?_⟩
  intro D _ _ σ
  constructor
  · intro hσ
    let e := LinearEquiv.ofInjective (stableCoefficient p s r V) hc
    let τ := e.symm.toLinearMap.comp (σ.codRestrict _ fun δ => (hr _).mpr (hσ δ))
    have hτ : (stableCoefficient p s r V).comp τ = σ := by
      ext δ
      exact congrArg Subtype.val (e.apply_symm_apply (⟨σ δ, (hr _).mpr (hσ δ)⟩))
    refine ⟨τ, hτ, ?_⟩
    intro τ' hτ'
    ext δ
    exact hc (LinearMap.congr_fun (hτ'.trans hτ.symm) δ)
  · rintro ⟨τ, hτ, -⟩ δ
    exact (hr _).mp ⟨τ δ, LinearMap.congr_fun hτ δ⟩

end Langlands.Stabilization.Local.Weighted.Expansions
