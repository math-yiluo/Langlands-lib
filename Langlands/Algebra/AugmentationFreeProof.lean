import Langlands.Algebra.AugmentationFree

/-! # The action of an augmented algebra on lifted generators -/

open scoped TensorProduct

namespace Langlands.Algebra

universe u v w

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  {M : Type w} [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]

/-- A submodule generating modulo nilpotent multiples already generates. -/
private theorem top_of_nilpotent (J : Submodule F A) (hn : IsNilpotent J)
    (N : Submodule A M) (h : ⊤ ≤ N.restrictScalars F ⊔ J • (⊤ : Submodule F M)) : N = ⊤ := by
  have hstable : J • N.restrictScalars F ≤ N.restrictScalars F :=
    Submodule.smul_le.mpr fun a _ x hx => N.smul_mem a hx
  have hall (n : ℕ) : ⊤ ≤ N.restrictScalars F ⊔ J ^ n • (⊤ : Submodule F M) := by
    induction n with
    | zero => rw [pow_zero, Submodule.one_smul, sup_top_eq]
    | succ n ih =>
      refine h.trans ((sup_le_sup le_rfl (Submodule.smul_mono (le_refl J) ih)).trans ?_)
      rw [Submodule.smul_sup, pow_succ']
      change _ ≤ N.restrictScalars F ⊔ (J • J ^ n) • (⊤ : Submodule F M)
      rw [Submodule.smul_assoc]
      exact sup_le le_sup_left (sup_le (hstable.trans le_sup_left) le_sup_right)
  obtain ⟨n, hn⟩ := hn
  have ht := hall n
  change J ^ n = ⊥ at hn
  rw [hn, Submodule.bot_smul, sup_bot_eq] at ht
  exact top_unique fun x _ => ht (Submodule.mem_top : x ∈ (⊤ : Submodule F M))

/-- Modulo the augmentation ideal, a tensor can be represented with first factor one. -/
private theorem tensor_mod_augmentation (ε : A →ₐ[F] F)
    {E : Type w} [AddCommGroup E] [Module F E] (x : A ⊗[F] E) :
    ∃ e : E, x - 1 ⊗ₜ[F] e ∈ ε.toLinearMap.ker • (⊤ : Submodule F (A ⊗[F] E)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    refine ⟨ε a • y, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.sub_tmul]
    have ha : a - algebraMap F A (ε a) ∈ ε.toLinearMap.ker := by
      change ε (a - algebraMap F A (ε a)) = 0
      rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
    have h := Submodule.smul_mem_smul ha
      (Submodule.mem_top : 1 ⊗ₜ[F] y ∈ (⊤ : Submodule F (A ⊗[F] E)))
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, ?_⟩
    rw [TensorProduct.tmul_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

/-- Multiplication identifies the induced module on a complement with the projective module. -/
theorem augmentationFree : AugmentationFreeStatement.{u, v, w} := by
  intro F _ A _ _ ε M _ _ _ _ _ E hn hE
  let J := ε.toLinearMap.ker
  let T := A ⊗[F] E
  let μ : T →ₗ[A] M := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (E →ₗ[F] M) E.subtype)
  have hμ (a : A) (e : E) : μ (a ⊗ₜ[F] e) = a • (e : M) := rfl
  have hr : μ.range = ⊤ := by
    apply top_of_nilpotent J hn
    have hle : E ≤ μ.range.restrictScalars F := by
      intro x hx
      exact ⟨1 ⊗ₜ[F] (⟨x, hx⟩ : E), by rw [hμ, one_smul]⟩
    exact hE.sup_eq_top.ge.trans (sup_le_sup hle le_rfl)
  obtain ⟨s, hs⟩ := μ.exists_rightInverse_of_surjective hr
  have hsec (y : M) : μ (s y) = y := DFunLike.congr_fun hs y
  have hker (x : T) (hx : μ x = 0) : x ∈ J • (⊤ : Submodule F T) := by
    obtain ⟨e, he⟩ := tensor_mod_augmentation ε x
    have he' : μ (x - 1 ⊗ₜ[F] e) ∈ J • (⊤ : Submodule F M) := by
      refine Submodule.smul_induction_on (p := fun z => μ z ∈ J • (⊤ : Submodule F M)) he ?_ ?_
      · intro a ha y _
        rw [map_smul]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · intro y z hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
    rw [map_sub, hx, hμ, one_smul, zero_sub] at he'
    have he0 : e = 0 := Subtype.ext <| Submodule.disjoint_def.mp hE.disjoint e e.property
      (neg_mem_iff.mp he')
    rwa [he0, TensorProduct.tmul_zero, sub_zero] at he
  have hs' : s.range = ⊤ := by
    apply top_of_nilpotent J hn
    intro x _
    refine Submodule.mem_sup.mpr ⟨s (μ x), ⟨μ x, rfl⟩, x - s (μ x), hker _ ?_, add_sub_cancel _ _⟩
    rw [map_sub, hsec, sub_self]
  have hinj : Function.Injective μ := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.mp hs' x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp hs' y
    rw [hsec, hsec] at hxy
    exact congrArg s hxy
  exact ⟨LinearEquiv.ofBijective μ ⟨hinj, LinearMap.range_eq_top.mp hr⟩, hμ⟩

end Langlands.Algebra
