import Langlands.Algebra.ExteriorFiltration
import Langlands.Algebra.ExteriorFreenessProof
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Isolating a summand in an exceptional layer -/

namespace Langlands.Algebra

universe u v w z

namespace ExteriorFiltration

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private theorem split (s : N →ₗ[A] M) (p : M →ₗ[A] N) (h : Function.LeftInverse p s) :
    IsCompl s.range p.ker := by
  constructor
  · refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨x, rfl⟩ hx
    have hx' : p (s x) = 0 := hx
    rw [h x] at hx'
    rw [hx', map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    exact Submodule.mem_sup.mpr ⟨s (p x), ⟨_, rfl⟩, x - s (p x),
      by rw [LinearMap.mem_ker, map_sub, h (p x), sub_self], add_sub_cancel _ _⟩

/-- A free quotient splits, so the extension of two free modules is free. -/
private theorem extension (K : Submodule A M) (hK : Module.Free A K)
    (hQ : Module.Free A (M ⧸ K)) : Module.Free A M := by
  obtain ⟨s, hs⟩ := K.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr K.mkQ_surjective)
  have hc := (split s K.mkQ (fun x => LinearMap.congr_fun hs x)).symm
  rw [Submodule.ker_mkQ] at hc
  have _ := Module.Free.of_equiv (K.quotientEquivOfIsCompl s.range hc)
  exact Module.Free.of_equiv (K.prodEquivOfIsCompl s.range hc)

private theorem lower (K H : Submodule A M) (h : K ≤ H)
    (hK : Module.Free A K) (hQ : Module.Free A (H ⧸ K.comap H.subtype)) :
    Module.Free A H := by
  apply extension (K.comap H.subtype) _ hQ
  rw [← Submodule.range_inclusion K H h]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ (Submodule.inclusion_injective h))

private theorem upper (K H : Submodule A M) (h : K ≤ H)
    (hH : Module.Free A (M ⧸ H)) (hQ : Module.Free A (H ⧸ K.comap H.subtype)) :
    Module.Free A (M ⧸ K) := by
  apply extension (H.map K.mkQ)
  · have e := (K.mkQ.comp H.subtype).quotKerEquivRange
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.range_comp, Submodule.range_subtype] at e
    exact Module.Free.of_equiv e
  · exact Module.Free.of_equiv (Submodule.quotientQuotientEquivQuotient K H h).symm

private theorem outer (L : ℤ → Submodule A M) (l k u : ℤ)
    (hm : Monotone L) (hl : L l = ⊥) (hu : L u = ⊤) (hlk : l ≤ k) (hku : k < u)
    (hf : ∀ j, l ≤ j → j < u → j ≠ k →
      Module.Free A ((L (j + 1)) ⧸ (L j).comap (L (j + 1)).subtype)) :
    Module.Free A (L k) ∧ Module.Free A (M ⧸ L (k + 1)) := by
  have below : ∀ j, l ≤ j → j ≤ k → Module.Free A (L j) := by
    refine Int.leInduction ?_ ?_
    · intro _
      rw [hl]
      infer_instance
    · intro j hj ih hjk
      exact lower _ _ (hm (by omega)) (ih (by omega)) (hf j hj (by omega) (by omega))
  have above : ∀ j, j ≤ u → k < j → Module.Free A (M ⧸ L j) := by
    refine Int.leInductionDown ?_ ?_
    · intro _
      rw [hu]
      infer_instance
    · intro j hj ih hkj
      have h := hf (j - 1) (by omega) (by omega) (by omega)
      rw [sub_add_cancel] at h
      exact upper _ _ (hm (by omega)) (ih (by omega)) h
  exact ⟨below k hlk le_rfl, above (k + 1) (by omega) (by omega)⟩

private theorem retract (F : Type u) [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (P : Type w) [AddCommGroup P] [Module F P] [Module (ExteriorAlgebra F V) P]
    [IsScalarTower F (ExteriorAlgebra F V) P] [Module.Finite F P] [Module.Free (ExteriorAlgebra F V) P]
    (T : Type z) [AddCommGroup T] [Module (ExteriorAlgebra F V) T]
    (s : T →ₗ[ExteriorAlgebra F V] P) (p : P →ₗ[ExteriorAlgebra F V] T)
    (hps : Function.LeftInverse p s) : Module.Free (ExteriorAlgebra F V) T := by
  have _ := exteriorSummand F V P s.range p.ker (split s p hps)
  exact Module.Free.of_equiv (LinearEquiv.ofInjective s hps.injective).symm

end ExteriorFiltration

open ExteriorFiltration in
/-- Freeness of a layer and all its retracts from freeness off that degree. -/
theorem exteriorFiltration : ExteriorFiltrationStatement.{u,v,w,z} := by
  intro F _ V _ _ _ A M _ _ _ _ _ _ L l k u hm hl hu hlk hku Q hf
  obtain ⟨hb, ha⟩ := outer L l k u hm hl hu hlk hku hf
  have hQ : Module.Free A (Q k) :=
    exteriorSubquotient F V M (L k) (L (k + 1)) (hm (by omega)) hb ha
  refine ⟨hQ, ?_⟩
  have _ : Module.Finite F (L (k + 1)) :=
    inferInstanceAs (Module.Finite F ((L (k + 1)).restrictScalars F))
  have _ : Module.Finite F (Q k) := Module.Finite.of_surjective
    (((L k).comap (L (k + 1)).subtype).mkQ.restrictScalars F)
    ((L k).comap (L (k + 1)).subtype).mkQ_surjective
  exact retract F V (Q k)

end Langlands.Algebra
