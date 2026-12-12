import Langlands.Algebra.HarishChandra.NilpotentModuleExponential
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Weight multiplicities for modules of a complex split Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieModule

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ L}

/-- The simultaneous eigenspace of the Cartan in a module given by its Lie action. -/
def lieHomWeightSpace (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : H →ₗ[ℂ] ℂ) : Submodule ℂ V :=
  ⨅ X : H, (d (X : L)).eigenspace (χ X)

theorem mem_lieHomWeightSpace {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {χ : H →ₗ[ℂ] ℂ} {v : V} :
    v ∈ lieHomWeightSpace d χ ↔ ∀ X : H, d (X : L) v = χ X • v := by
  simp only [lieHomWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

variable {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} (b : Module.Basis I ℂ V) (η : I → H →ₗ[ℂ] ℂ)
  (hb : ∀ i (X : H), d (X : L) (b i) = η i X • b i)

include hb

private theorem weightBasis_coord_eq_zero {χ : H →ₗ[ℂ] ℂ} {v : V}
    (hv : v ∈ lieHomWeightSpace d χ) {i : I} (hi : η i ≠ χ) : b.coord i v = 0 := by
  classical
  by_contra hc
  apply hi
  ext X
  have hcomp : (b.coord i).comp (d (X : L)) = η i X • b.coord i := by
    apply b.ext
    intro j
    change b.coord i (d (X : L) (b j)) = η i X * b.coord i (b j)
    rw [hb j X, map_smul]
    by_cases hj : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, hj]
  have he := LinearMap.congr_fun hcomp v
  change b.coord i (d (X : L) v) = η i X * b.coord i v at he
  rw [mem_lieHomWeightSpace.mp hv X, map_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ hc he.symm

private theorem lieHomWeightSpace_eq_span [Fintype I] (χ : H →ₗ[ℂ] ℂ) :
    lieHomWeightSpace d χ = Submodule.span ℂ (Set.range fun i : {i // η i = χ} => b i) := by
  classical
  apply le_antisymm
  · intro v hv
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : η i = χ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [← Module.Basis.coord_apply, weightBasis_coord_eq_zero b η hb hv hi, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_lieHomWeightSpace.mpr fun X => by simpa only [i.property] using hb i X

private theorem lieHomWeightSpace_finrank [Fintype I] (χ : H →ₗ[ℂ] ℂ) :
    Module.finrank ℂ (lieHomWeightSpace d χ) = Nat.card {i // η i = χ} := by
  classical
  rw [lieHomWeightSpace_eq_span b η hb χ, Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (Module.Basis.span
    (b.linearIndependent.comp (f := fun i : {i // η i = χ} => (i : I)) Subtype.val_injective))

omit hb in
private theorem root_action_mem {α χ : H →ₗ[ℂ] ℂ} {x : L} {v : V}
    (hx : x ∈ weightSpace L ⇑α) (hv : v ∈ lieHomWeightSpace d χ) :
    d x v ∈ lieHomWeightSpace d (χ + α) := by
  refine mem_lieHomWeightSpace.mpr fun X => ?_
  have hroot : ⁅(X : L), x⁆ = α X • x := (mem_weightSpace _ _).mp hx X
  have hsmul : d (α X • x) = α X • d x := d.map_smul _ _
  have he := LinearMap.congr_fun (d.map_lie (X : L) x) v
  change d ⁅(X : L), x⁆ v = d (X : L) (d x v) - d x (d (X : L) v) at he
  rw [hroot, hsmul, LinearMap.smul_apply,
    mem_lieHomWeightSpace.mp hv X, map_smul] at he
  rw [← sub_add_cancel (d (X : L) (d x v)) (χ X • d x v), ← he]
  simp only [LinearMap.add_apply, add_smul, add_comm]

/-- A nonzero root acts nilpotently on a module with a finite weight basis. -/
theorem isNilpotent_action_of_mem_weightSpace [Fintype I] {α : H →ₗ[ℂ] ℂ}
    (hα : α ≠ 0) {x : L} (hx : x ∈ weightSpace L ⇑α) : IsNilpotent (d x) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : H, α X ≠ 0 := by
    by_contra! h
    exact hα (LinearMap.ext h)
  have hexit (i : I) : ∃ n : ℕ, η i + n • α ∉ Set.range η := by
    by_contra! h
    apply (Set.finite_range η).not_infinite
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => η i + n • α) ?_ h
    intro m n hmn
    have he := DFunLike.congr_fun hmn X
    change η i X + m • α X = η i X + n • α X at he
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    have he' : (m : ℂ) = n := mul_right_cancel₀ hX (add_left_cancel he)
    exact_mod_cast he'
  have hpow (i : I) (n : ℕ) : (d x ^ n) (b i) ∈ lieHomWeightSpace d (η i + n • α) := by
    induction n with
    | zero => simpa using mem_lieHomWeightSpace.mpr (hb i)
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
      exact root_action_mem hx ih
  choose n hn using hexit
  refine ⟨∑ i, n i, b.ext fun i => ?_⟩
  have hi : (d x ^ n i) (b i) = 0 := by
    apply b.repr.injective
    ext j
    simpa only [← Module.Basis.coord_apply, map_zero, Finsupp.zero_apply] using
      weightBasis_coord_eq_zero b η hb (hpow i (n i)) (fun hj => hn i ⟨j, hj⟩)
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel hle, pow_add, Module.End.mul_apply, hi, map_zero, LinearMap.zero_apply]

private theorem lieHomWeightSpace_finrank_reflection [FiniteDimensional ℂ L] [Fintype I]
    (hC : IsSplitCartan H) {α : H →ₗ[ℂ] ℂ} {h : H} {e f : L}
    (he : e ∈ weightSpace L ⇑α) (hf : f ∈ weightSpace L (-⇑α)) (hef : ⁅e, f⁆ = (h : L))
    (hα : α h = 2) (s : (H →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (H →ₗ[ℂ] ℂ)) (hs : ∀ χ, s χ = χ - χ h • α)
    (χ : H →ₗ[ℂ] ℂ) :
    Module.finrank ℂ (lieHomWeightSpace d χ) = Module.finrank ℂ (lieHomWeightSpace d (s χ)) := by
  have hα₀ : α ≠ 0 := fun hz => two_ne_zero (hα.symm.trans (by simp [hz]))
  have heD := isNilpotent_action_of_mem_weightSpace b η hb hα₀ he
  have hf' : -f ∈ weightSpace L (⇑(-α)) := (weightSpace L (-⇑α)).neg_mem hf
  have hfD := isNilpotent_action_of_mem_weightSpace b η hb (neg_ne_zero.mpr hα₀) hf'
  obtain ⟨E, hE, heN, hfN, hprod⟩ := hC.exists_reflection_lieEquiv he hf hef hα
  let T := cartanReflection α h hα
  let Ue := nilpotentModuleExp (d e) heD
  let Uf := nilpotentModuleExp (d (-f)) hfD
  let U := (Ue.trans Uf).trans Ue
  have hInt (X : H) (v : V) : d (T X : L) (U v) = U (d (X : L) v) := by
    have hTX : E (X : L) = (T X : L) := hE X
    rw [← hTX, hprod]
    change d (nilpotentAdjointExp e heN (nilpotentAdjointExp (-f) hfN
      (nilpotentAdjointExp e heN (X : L)))) (Ue (Uf (Ue v))) = Ue (Uf (Ue (d (X : L) v)))
    rw [nilpotentModuleExp_intertwines d e heN heD,
      nilpotentModuleExp_intertwines d (-f) hfN hfD, nilpotentModuleExp_intertwines d e heN heD]
  have hs_apply (X : H) : s χ X = χ (T.symm X) := by
    rw [hs]
    change χ X - χ h * α X = χ (X - α X • h)
    simp [mul_comm]
  have hU (v : V) : U v ∈ lieHomWeightSpace d (s χ) ↔ v ∈ lieHomWeightSpace d χ := by
    simp only [mem_lieHomWeightSpace]
    constructor
    · intro hv X
      have heq := hv (T X)
      rw [hInt, hs_apply, T.symm_apply_apply, ← map_smul] at heq
      exact U.injective heq
    · intro hv X
      calc
        d (X : L) (U v) = U (d (T.symm X : L) v) := by
          simpa only [T.apply_symm_apply] using hInt (T.symm X) v
        _ = s χ X • U v := by rw [hv, map_smul, hs_apply]
  have hm : (lieHomWeightSpace d χ).map U.toLinearMap = lieHomWeightSpace d (s χ) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hU w).mpr hw
    · intro hv
      refine ⟨U.symm v, (hU _).mp ?_, U.apply_symm_apply v⟩
      simpa only [U.apply_symm_apply] using hv
  rw [← hm, U.finrank_map_eq]

/-- Each Weyl element permutes the weights of a finite weight basis with multiplicities. -/
theorem exists_perm_weightBasis [FiniteDimensional ℂ L] [Fintype I] (hC : IsSplitCartan H)
    (s : rootReflectionGroup H) : ∃ p : Equiv.Perm I, ∀ i, η (p i) = s.1 (η i) := by
  classical
  have hinv (χ : H →ₗ[ℂ] ℂ) : Module.finrank ℂ (lieHomWeightSpace d χ) =
      Module.finrank ℂ (lieHomWeightSpace d (s.1 χ)) := by
    rcases s with ⟨s, hs⟩
    unfold rootReflectionGroup at hs
    revert χ
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨α, h, e, f, he, hf, hef, hα, hs⟩ := hs
      exact lieHomWeightSpace_finrank_reflection b η hb hC he hf hef hα s hs
    | one => intro χ; rfl
    | mul s t _ _ ihs iht =>
      intro χ
      exact (iht χ).trans (ihs (t χ))
    | inv s _ ih =>
      intro χ
      exact (congrArg (fun ξ => Module.finrank ℂ (lieHomWeightSpace d ξ))
        (s.apply_symm_apply χ)).symm.trans (ih (s.symm χ)).symm
  let E (χ : H →ₗ[ℂ] ℂ) : {i // s.1 (η i) = χ} ≃ {i // η i = χ} :=
    (Equiv.subtypeEquivRight fun _ => s.1.toEquiv.eq_symm_apply.symm).trans
      (Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← lieHomWeightSpace_finrank b η hb, ← lieHomWeightSpace_finrank b η hb]
        exact (hinv (s.1.symm χ)).trans (congrArg
          (fun ξ => Module.finrank ℂ (lieHomWeightSpace d ξ)) (s.1.apply_symm_apply χ))))
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

end Langlands.Algebra.HarishChandra
