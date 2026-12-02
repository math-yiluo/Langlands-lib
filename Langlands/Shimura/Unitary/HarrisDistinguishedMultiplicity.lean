import Langlands.Representation.IrreducibleTensorEvaluation
import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Shimura.Unitary.HarrisScalarLieAtDistinguished

/-! # The multiplicity space of a commuting Harris type -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}
  {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (harrisKInfinity n I d) V)
  (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (α : Representation ℂ (harrisScalarAtDistinguished n I d) E)

/-- The intertwiners from a type of the scalar-at-distinguished subgroup into the Harris module. -/
abbrev HarrisMultiplicity := α.IntertwiningMap (ρ.comp (harrisScalarAtDistinguished n I d).subtype)

private def postcompose (D : Module.End ℂ V)
    (hD : ∀ h : harrisScalarAtDistinguished n I d, ∀ v, D (ρ h.val v) = ρ h.val (D v)) :
    Module.End ℂ (HarrisMultiplicity ρ α) where
  toFun T :=
    { toLinearMap := D.comp T.toLinearMap
      isIntertwining' h := LinearMap.ext fun e => by
        change D (T (α h e)) = ρ h.val (D (T e))
        rw [T.isIntertwining]
        exact hD h (T e) }
  map_add' T S := Representation.IntertwiningMap.ext (LinearMap.comp_add _ _ _)
  map_smul' c T := Representation.IntertwiningMap.ext (LinearMap.comp_smul _ _ _)

private theorem compact_commute (k : specialUnitaryCompact n (n - 1))
    (h : harrisScalarAtDistinguished n I d) (v : V) :
    ρ (harrisDistinguishedCompact d k) (ρ h.val v) = ρ h.val (ρ (harrisDistinguishedCompact d k) v) := by
  have H := congrArg (fun u : harrisKInfinity n I d => ρ u v)
    (harrisDistinguishedCompact_commute_scalar k h).eq
  simpa only [map_mul, Module.End.mul_apply] using H

private theorem lie_commute (hGK : (harrisPair n I d).IsGKModule ρ π) (Y : sl (Fin n) ℂ)
    (h : harrisScalarAtDistinguished n I d) (v : V) :
    π (harrisDistinguishedLie d Y) (ρ h.val v) = ρ h.val (π (harrisDistinguishedLie d Y) v) := by
  have H := hGK.2.2.2 h.val (harrisDistinguishedLie d Y) v
  change ρ h.val (π (harrisDistinguishedLie d Y) v) =
    π (harrisAd n I d h.val.val (harrisDistinguishedLie d Y)) (ρ h.val v) at H
  rw [harrisAd_scalarAtDistinguished] at H
  exact H.symm

/-- The distinguished compact action on a multiplicity space is postcomposition. -/
def harrisMultiplicityRepresentation :
    Representation ℂ (specialUnitaryCompact n (n - 1)) (HarrisMultiplicity ρ α) where
  toFun k := postcompose ρ α (ρ (harrisDistinguishedCompact d k)) (compact_commute ρ k)
  map_one' := by
    ext T e
    change ρ (harrisDistinguishedCompact d 1) (T e) = T e
    simp
  map_mul' k k' := by
    ext T e
    change ρ (harrisDistinguishedCompact d (k * k')) (T e) =
      ρ (harrisDistinguishedCompact d k) (ρ (harrisDistinguishedCompact d k') (T e))
    simp

/-- The distinguished Lie action on a multiplicity space is postcomposition. -/
def harrisMultiplicityLie (hGK : (harrisPair n I d).IsGKModule ρ π) :
    sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (HarrisMultiplicity ρ α) where
  toFun Y := postcompose ρ α (π (harrisDistinguishedLie d Y)) (lie_commute ρ π hGK Y)
  map_add' Y Z := by
    ext T e
    change π (harrisDistinguishedLie d (Y + Z)) (T e) =
      π (harrisDistinguishedLie d Y) (T e) + π (harrisDistinguishedLie d Z) (T e)
    simp
  map_smul' c Y := by
    ext T e
    change π (harrisDistinguishedLie d (c • Y)) (T e) = c • π (harrisDistinguishedLie d Y) (T e)
    simp
  map_lie' {Y Z} := by
    ext T e
    change π (harrisDistinguishedLie d ⁅Y, Z⁆) (T e) =
      π (harrisDistinguishedLie d Y) (π (harrisDistinguishedLie d Z) (T e)) -
      π (harrisDistinguishedLie d Z) (π (harrisDistinguishedLie d Y) (T e))
    rw [LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rfl

@[simp] theorem harrisMultiplicityRepresentation_apply (k : specialUnitaryCompact n (n - 1))
    (T : HarrisMultiplicity ρ α) (e : E) :
    (harrisMultiplicityRepresentation ρ α k T) e = ρ (harrisDistinguishedCompact d k) (T e) := rfl

@[simp] theorem harrisMultiplicityLie_apply (hGK : (harrisPair n I d).IsGKModule ρ π)
    (Y : sl (Fin n) ℂ) (T : HarrisMultiplicity ρ α) (e : E) :
    (harrisMultiplicityLie ρ π α hGK Y T) e = π (harrisDistinguishedLie d Y) (T e) := rfl

/-- Evaluation sends a multiplicity tensor `T ⊗ e` to `T(e)` in the Harris module. -/
abbrev harrisMultiplicityEval : (HarrisMultiplicity ρ α) ⊗[ℂ] E →ₗ[ℂ] V :=
  intertwinerTensorEvaluation α (ρ.comp (harrisScalarAtDistinguished n I d).subtype)

private abbrev evalOn (U : Submodule ℂ (HarrisMultiplicity ρ α)) : U ⊗[ℂ] E →ₗ[ℂ] V :=
  (harrisMultiplicityEval ρ α).comp (TensorProduct.map U.subtype LinearMap.id)

private theorem evalOn_stable (U : Submodule ℂ (HarrisMultiplicity ρ α)) (D : Module.End ℂ V)
    (h : ∀ (T : U) (e : E), D ((T : HarrisMultiplicity ρ α) e) ∈ (evalOn ρ α U).range) :
    ∀ v ∈ (evalOn ρ α U).range, D v ∈ (evalOn ρ α U).range := by
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul T e => exact h T e
  | add s t hs ht => simpa only [map_add] using (evalOn ρ α U).range.add_mem hs ht

private theorem evalOn_range_top (hn : 0 < n)
    (hGK : (harrisPair n I d).IsGKModule ρ π) (hirr : IsIrreducibleGKModule ρ π)
    [α.IsIrreducible] {e : E} (he : e ≠ 0)
    (U : Submodule ℂ (HarrisMultiplicity ρ α)) (hU : U ≠ ⊥)
    (hK : ∀ k, ∀ T ∈ U, harrisMultiplicityRepresentation ρ α k T ∈ U)
    (hπ : ∀ Y, ∀ T ∈ U, harrisMultiplicityLie ρ π α hGK Y T ∈ U) :
    (evalOn ρ α U).range = ⊤ := by
  let S := (evalOn ρ α U).range
  have hH (h : harrisScalarAtDistinguished n I d) : ∀ v ∈ S, ρ h.val v ∈ S := by
    apply evalOn_stable ρ α U
    intro T x
    refine ⟨T ⊗ₜ[ℂ] α h x, ?_⟩
    exact Representation.IntertwiningMap.isIntertwining α _ T.val h x
  have hKd (k : specialUnitaryCompact n (n - 1)) :
      ∀ v ∈ S, ρ (harrisDistinguishedCompact d k) v ∈ S := by
    apply evalOn_stable ρ α U
    intro T x
    exact ⟨(⟨harrisMultiplicityRepresentation ρ α k T.val, hK k _ T.property⟩ : U) ⊗ₜ[ℂ] x, rfl⟩
  have hsl (Y : sl (Fin n) ℂ) : ∀ v ∈ S, π (harrisDistinguishedLie d Y) v ∈ S := by
    apply evalOn_stable ρ α U
    intro T x
    exact ⟨(⟨harrisMultiplicityLie ρ π α hGK Y T.val, hπ Y _ T.property⟩ : U) ⊗ₜ[ℂ] x, rfl⟩
  have hS (k : harrisKInfinity n I d) (v : V) (hv : v ∈ S) : ρ k v ∈ S := by
    obtain ⟨k', h, rfl⟩ := harrisKInfinity_exists_distinguished_mul_scalar hn k
    rw [map_mul, Module.End.mul_apply]
    exact hKd k' _ (hH h v hv)
  have hSπ (Y : HarrisLieAlgebra n I) (v : V) (hv : v ∈ S) : π Y v ∈ S := by
    let Z := harrisDistinguishedLie d (slProjection ℂ (Fin n) (Y.matrices d))
    have hZ : π Z v ∈ S := hsl _ _ hv
    have hY : π (Y - Z) v ∈ S :=
      harrisScalarLie_stable hGK S hH (sub_harrisDistinguishedLie_mem_scalarLie Y) v hv
    have hsum : Y = Z + (Y - Z) := by abel
    rw [hsum, map_add, LinearMap.add_apply]
    exact S.add_mem hZ hY
  rcases hirr.2 S hS hSπ with hb | ht
  · obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have hm : T e ∈ S := ⟨(⟨T, hT⟩ : U) ⊗ₜ[ℂ] e, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    exact (hT0 (intertwiner_eval_injective α _ he (by simpa using hm))).elim
  · exact ht

/-- Evaluation is a linear bijection for any finite irreducible type which occurs in an
irreducible Harris module. -/
theorem harrisMultiplicityEval_bijective (hn : 0 < n) (hGK : (harrisPair n I d).IsGKModule ρ π)
    (hirr : IsIrreducibleGKModule ρ π) [α.IsIrreducible] [FiniteDimensional ℂ E]
    [Nontrivial (HarrisMultiplicity ρ α)] {e : E} (he : e ≠ 0) :
    Function.Bijective (harrisMultiplicityEval ρ α) := by
  refine ⟨intertwinerTensorEvaluation_injective α _, ?_⟩
  have h := evalOn_range_top ρ π α hn hGK hirr he (⊤ : Submodule ℂ (HarrisMultiplicity ρ α))
    top_ne_bot (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  intro v
  have hv : v ∈ (evalOn ρ α ⊤).range := h ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := hv
  exact ⟨TensorProduct.map (⊤ : Submodule ℂ (HarrisMultiplicity ρ α)).subtype LinearMap.id t, rfl⟩

/-- The multiplicity space of a finite irreducible occurring type is irreducible under the
distinguished compact and Lie actions. -/
theorem isIrreducibleGKModule_harrisMultiplicity (hn : 0 < n)
    (hGK : (harrisPair n I d).IsGKModule ρ π) (hirr : IsIrreducibleGKModule ρ π)
    [α.IsIrreducible] [FiniteDimensional ℂ E] [Nontrivial (HarrisMultiplicity ρ α)]
    {e : E} (he : e ≠ 0) :
    IsIrreducibleGKModule (harrisMultiplicityRepresentation ρ α) (harrisMultiplicityLie ρ π α hGK) := by
  refine ⟨inferInstance, fun U hK hπ => ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  have hr := evalOn_range_top ρ π α hn hGK hirr he U hU hK hπ
  apply eq_top_iff.mpr
  intro T _
  have hm : harrisMultiplicityEval ρ α (T ⊗ₜ[ℂ] e) ∈ (evalOn ρ α U).range :=
    hr ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := hm
  have ht' : TensorProduct.map U.subtype (LinearMap.id : E →ₗ[ℂ] E) t = T ⊗ₜ[ℂ] e :=
    intertwinerTensorEvaluation_injective α _ ht
  have hz : U.mkQ.comp U.subtype = 0 := by
    apply LinearMap.ext
    intro z
    exact (Submodule.Quotient.mk_eq_zero U).mpr z.property
  have H := congrArg (TensorProduct.map U.mkQ (LinearMap.id : E →ₗ[ℂ] E)) ht'
  rw [TensorProduct.map_map, hz, TensorProduct.map_tmul, LinearMap.id_apply] at H
  have heq : U.mkQ T ⊗ₜ[ℂ] e = 0 := by simpa using H.symm
  exact (Submodule.Quotient.mk_eq_zero U).mp (by
    by_contra ht0
    exact TensorMultiplicity.tmul_ne_zero ht0 he heq)

end Langlands.Shimura
