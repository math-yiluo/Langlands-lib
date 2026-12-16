import Langlands.Representation.RealReductive.VoganLieWeyl
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Unitary restrictions and opposite-root covariants -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra
open scoped InnerProductSpace ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {V : Type v} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Conjugation for a real form acting by skew operators on the module. -/
structure UnitaryForm where
  bar : Q →ₗ⋆[ℂ] Q
  involutive : Function.Involutive bar
  bracket : ∀ x y, bar ⁅x,y⁆ = ⁅bar x,bar y⁆
  inner_action : ∀ x v w, ⟪v,τ x w⟫_ℂ = -⟪τ (bar x) v,w⟫_ℂ

variable {τ} (F : UnitaryForm τ)
include F in
theorem UnitaryForm.hasDisjointSubspaces (hl : LocallyFinite τ) : HasDisjointSubspaces τ := by
  intro D hd hs
  obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hd)
  obtain ⟨E,he,hv',he'⟩ := hl v
  let W := D ⊓ E
  let _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ E from inf_le_right)
  refine ⟨Wᗮ ⊓ E,?_,?_,?_⟩
  · intro h
    have hh := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (show W ≤ E from inf_le_right)
    rw [h,sup_bot_eq] at hh
    exact hv ((show W ≤ D from inf_le_left) (hh.symm ▸ hv'))
  · apply Submodule.disjoint_def.mpr
    intro w hw hw'
    exact inner_self_eq_zero.mp ((W.mem_orthogonal w).mp hw.1 w ⟨hw',hw.2⟩)
  · intro x w hw
    refine ⟨(W.mem_orthogonal _).mpr ?_,he' x w hw.2⟩
    intro y hy
    rw [F.inner_action,(W.mem_orthogonal w).mp hw.1 _ ⟨hs _ _ hy.1,he' _ _ hy.2⟩,neg_zero]

variable {H : LieSubalgebra ℂ Q} {X : H}

theorem UnitaryForm.bar_opposite (hH : ∀ t : H, F.bar t ∈ H) (hX : F.bar X = -X.val)
    {x : Q} (hx : x ∈ positiveRootSubmodule H (-X)) : F.bar x ∈ positiveRootSubmodule H X := by
  suffices h : positiveRootSubmodule H (-X) ≤ (positiveRootSubmodule H X).comap F.bar from h hx
  refine iSup_le fun α => iSup_le fun hα y hy => ?_
  let b : H → H := fun h => ⟨F.bar h,hH h⟩
  let β : H → ℂ := fun h => conj (α (b h))
  have hb : b X = -X := Subtype.ext hX
  have hβ : 0 < (β X).re := by simpa only [β,hb,Complex.conj_re] using hα
  have hw : F.bar y ∈ LieModule.weightSpace Q β := by
    apply (LieModule.mem_weightSpace _ _).mpr
    intro t
    have h : ⁅(F.bar t),y⁆ = α (b t) • y := (LieModule.mem_weightSpace _ _).mp hy (b t)
    change ⁅(t : Q), F.bar y⁆ = conj (α (b t)) • F.bar y
    have he := congrArg F.bar h
    rw [F.bracket,F.involutive,map_smulₛₗ] at he
    exact he
  exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ hw)

theorem UnitaryForm.inner_cartan (hH : ∀ t : H, F.bar t ∈ H)
    {μ : Module.Dual ℂ H} {v : V} (hv : IsHighest τ X μ v) (t : H) (w : V) :
    ⟪v,τ t w⟫_ℂ = μ t * ⟪v,w⟫_ℂ := by
  have hm : τ (F.bar t) v = μ ⟨F.bar t,hH t⟩ • v := hv.2.1 ⟨F.bar t,hH t⟩
  have he := F.inner_action t v v
  rw [hv.2.1,inner_smul_right,hm,inner_smul_left,← neg_mul] at he
  have hμ := mul_right_cancel₀ (inner_self_ne_zero.mpr hv.1) he
  rw [F.inner_action,hm,inner_smul_left,← neg_mul,← hμ]

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {I : Type i} (C : VoganLieResolution π I) {j : Q →ₗ⁅ℂ⁆ L}
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}

/-- A highest vector supplies a nonzero scalar covariant whenever every
acting element splits into a Cartan term and an opposite-root term. -/
theorem UnitaryForm.not_acyclic_of_highest (G : UnitaryForm (π.comp j))
    (hH : ∀ t : H, G.bar t ∈ H) (hX : G.bar X = -X.val)
    {μ : Module.Dual ℂ H} {v : V} (hv : IsHighest (π.comp j) X μ v)
    (ha : ∀ a ∈ A, ∃ t : H, ∃ y ∈ positiveRootSubmodule H (-X),
      a = j t + j y ∧ χ a = μ t) : ¬ C.Acyclic A χ := by
  apply C.not_acyclic_of_covariant (f := innerₛₗ ℂ v)
  · intro a ha' w
    obtain ⟨t,y,hy,he,hχ⟩ := ha a ha'
    rw [innerₛₗ_apply_apply,innerₛₗ_apply_apply,hχ,he,map_add,LinearMap.add_apply,inner_add_right]
    change ⟪v, (π.comp j) t w⟫_ℂ + ⟪v, (π.comp j) y w⟫_ℂ = _
    rw [G.inner_cartan hH hv,G.inner_action,hv.2.2 _ (G.bar_opposite hH hX hy),inner_zero_left,
      neg_zero,add_zero]
  · intro he
    exact (inner_self_ne_zero.mpr hv.1) (DFunLike.congr_fun he v)

end Langlands.RealReductive.VoganLieResolution
