import Langlands.Stabilization.Global.LocalCuspidal

/-! # Interpolation by separating multipliers of common trace functions -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Analysis.OperatorIdeals MeasureTheory

namespace Langlands.Stabilization.Global
universe i r k z y

private def liftedLinear (h : OperatorTraceLinearityStatement.{y})
    {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (T : LiftedTrace.{y} M Q) : Q →ₗ[ℂ] ℂ where
  toFun := T.value
  map_add' f g := by
    let _ := M.measurable
    have he : T.R T.lift ∘L T.induction.act (f + g) =
        T.R T.lift ∘L T.induction.act f + T.R T.lift ∘L T.induction.act g := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        T.induction.integrated, Submodule.coe_add, Pi.add_apply, add_smul]
      rw [integral_add (T.induction.integrable f v) (T.induction.integrable g v), map_add]
    unfold LiftedTrace.value
    rw [he, (h _).2.1 _ _ (T.traceClass f) (T.traceClass g)]
  map_smul' c f := by
    let _ := M.measurable
    have he : T.R T.lift ∘L T.induction.act (c • f) =
        c • (T.R T.lift ∘L T.induction.act f) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        T.induction.integrated, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, mul_smul, integral_smul, map_smul]
    unfold LiftedTrace.value
    rw [he, (h _).2.2 _ _ (T.traceClass f)]
    rfl

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  {R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P}

private theorem isolate (o : R.Orbit) (D : R.CuspidalImage o.1)
    (φ : R.Orbit → ℂ) (hφ : φ ∈ D.functions) (ho : φ o ≠ 0)
    (sep : ∀ t : R.Orbit, t.1 = o.1 → t ≠ o → φ t ≠ 0 →
      ∃ μ : R.Orbit → ℂ, μ t ≠ μ o ∧ ∀ ψ ∈ D.functions, μ * ψ ∈ D.functions)
    (U : Finset R.Orbit) (c : ℂ) :
    ∃ ψ ∈ D.functions, ∀ t ∈ U, ψ t = if t = o then c else 0 := by
  suffices h : ∃ ψ ∈ D.functions, ψ o = c ∧ ∀ t, φ t = 0 ∨ (t ∈ U ∧ t ≠ o) → ψ t = 0 by
    obtain ⟨ψ,hψ,hc,hz⟩ := h
    refine ⟨ψ,hψ,fun t ht => ?_⟩
    split
    · subst t
      exact hc
    · exact hz _ (.inr ⟨ht,by assumption⟩)
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨(c / φ o) • φ, D.functions.smul_mem _ hφ, ?_, ?_⟩
    · exact div_mul_cancel₀ _ ho
    · intro t ht
      simp only [Finset.notMem_empty, false_and, or_false] at ht
      simp [ht]
  | @insert t U _ ih =>
    obtain ⟨ψ,hψ,hc,hz⟩ := ih
    by_cases ht : t = o ∨ φ t = 0
    · refine ⟨ψ,hψ,hc,fun a ha => hz a ?_⟩
      rcases ha with h | ⟨ha,hao⟩
      · exact .inl h
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact .inl (ht.resolve_left hao)
      · exact .inr ⟨ha,hao⟩
    obtain ⟨hto,htφ⟩ := not_or.mp ht
    have hm : t.1 = o.1 := Classical.byContradiction fun hn => htφ (D.support _ hφ t hn)
    obtain ⟨μ,hμ,hmul⟩ := sep t hm hto htφ
    have hd : μ o - μ t ≠ 0 := sub_ne_zero.mpr hμ.symm
    refine ⟨(μ o - μ t)⁻¹ • (μ * ψ - μ t • ψ),
      D.functions.smul_mem _ (D.functions.sub_mem (hmul _ hψ) (D.functions.smul_mem _ hψ)), ?_, ?_⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, ← sub_mul,
        ← mul_assoc, inv_mul_cancel₀ hd, one_mul, hc]
    · intro a ha
      by_cases hat : a = t
      · subst a
        simp
      have hzero : ψ a = 0 := by
        apply hz
        simpa only [Finset.mem_insert, hat, false_or] using ha
      simp [hzero]

end LocalFamily.Expansion.Rows

theorem localCuspidal : LocalCuspidalStatement.{i,r,k,z,y} := by
  intro h A P R hs
  constructor
  · intro o
    obtain ⟨D,φ,hφ,hne,hsep⟩ := hs o
    refine ⟨D.bound,fun T c => ?_⟩
    obtain ⟨ψ,hψ,hval⟩ := LocalFamily.Expansion.Rows.isolate o D φ hφ hne hsep T c
    obtain ⟨X,hX,href,hocc⟩ := D.common _ hψ
    exact ⟨X,hX,fun a ha => (href a).trans (hval _ ha),
      fun j hj => (hocc j).trans (hval _ hj)⟩
  · constructor
    · intro m U c
      let S : Finset R.Orbit := U.image (Sigma.mk m)
      have hsingle (a : ↥U) : ∃ f : A.Q m, ∀ b : ↥U,
          (R.basis m b.val).value f = if b = a then c a else 0 := by
        obtain ⟨D,φ,hφ,hne,hsep⟩ := hs ⟨m,a.val⟩
        obtain ⟨ψ,hψ,hval⟩ := LocalFamily.Expansion.Rows.isolate
          ⟨m,a.val⟩ D φ hφ hne hsep S (c a)
        obtain ⟨X,_,href,_⟩ := D.common _ hψ
        refine ⟨X.val m,fun b => ?_⟩
        have hb := hval ⟨m,b.val⟩ (Finset.mem_image_of_mem _ b.property)
        have heq : ((⟨m,b.val⟩ : R.Orbit) = ⟨m,a.val⟩) ↔ b = a := by
          constructor
          · intro he
            exact Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)
          · rintro rfl
            rfl
        simp only [heq] at hb
        exact (href b.val).trans hb
      choose f hf using hsingle
      refine ⟨∑ a, f a,fun b => ?_⟩
      change liftedLinear h (R.basis m b.val) (∑ a, f a) = _
      rw [map_sum]
      change ∑ a, (R.basis m b.val).value (f a) = _
      simp [hf]
    · intro o
      obtain ⟨D,φ,hφ,hne,hsep⟩ := hs o
      refine ⟨D.bound,{o},rfl,?_,?_⟩
      · intro t ht
        exact congrArg Sigma.fst (show t = o from ht)
      intro U f
      obtain ⟨ψ,hψ,hval⟩ := LocalFamily.Expansion.Rows.isolate o D φ hφ hne hsep
        (U.image R.orbit) ((R.basis o.1 o.2).value (f o.1))
      obtain ⟨X,hX,_,hocc⟩ := D.common _ hψ
      refine ⟨X,hX,fun j hj => ?_⟩
      rw [hocc, hval _ (Finset.mem_image_of_mem _ hj), Set.mem_singleton_iff]
      split
      · rename_i he
        rw [he]
      · rfl

end Langlands.Stabilization.Global
