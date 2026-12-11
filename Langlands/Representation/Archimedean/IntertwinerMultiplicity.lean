import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.KFiniteDual
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Multiplicities of finite-dimensional representations from irreducible ones

For a group `K`, a complex vector space `E` with operators `π k`, and a finite-dimensional
representation `ρ` of `K` on `V`, `homSpace π ρ` is the space of linear maps `T : V → E` with
`T (ρ k v) = π k (T v)`. If `W ⊆ V` is a subrepresentation, restriction to `W` has kernel the
maps vanishing on `W`, which factor through `V ⧸ W`; hence
`dim homSpace π ρ ≤ dim homSpace π ρ|_W + dim homSpace π ρ_{V/W}`.

By induction on the dimension, a bound `dim Hom_K(τ, π) ≤ C dim τ` for the continuous irreducible
matrix representations `τ` of `K` gives the same bound for all continuous matrix representations
(`intertwiners_bound_of_irreducible`).
-/

set_option autoImplicit false

namespace Langlands.Archimedean

open Module
open scoped Matrix

section HomSpace

variable {K : Type*} [Group K] {E : Type*} [AddCommGroup E] [Module ℂ E]
  (π : K → E →ₗ[ℂ] E)

/-- The linear maps `T : V → E` with `T (ρ k v) = π k (T v)` for all `k` and `v`. -/
def homSpace {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    Submodule ℂ (V →ₗ[ℂ] E) where
  carrier := {T | ∀ k v, T (ρ k v) = π k (T v)}
  zero_mem' := by
    intro k v
    simp
  add_mem' {S T} hS hT := by
    intro k v
    simp [hS k v, hT k v]
  smul_mem' c T hT := by
    intro k v
    simp [hT k v]

theorem mem_homSpace {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (T : V →ₗ[ℂ] E) : T ∈ homSpace π ρ ↔ ∀ k v, T (ρ k v) = π k (T v) :=
  Iff.rfl

/-- Precomposition with a linear equivalence `e : V ≃ V'` carrying `ρ` to `ρ'`. -/
def homSpaceEquiv {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ K V) (ρ' : Representation ℂ K V') (e : V ≃ₗ[ℂ] V')
    (he : ∀ k v, e (ρ k v) = ρ' k (e v)) : homSpace π ρ' ≃ₗ[ℂ] homSpace π ρ where
  toFun T := ⟨T.1 ∘ₗ e.toLinearMap, fun k v => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he]
    exact T.2 k (e v)⟩
  invFun T := ⟨T.1 ∘ₗ e.symm.toLinearMap, fun k v => by
    have h : e.symm (ρ' k v) = ρ k (e.symm v) := by
      apply e.injective
      simp [he]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h]
    exact T.2 k (e.symm v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv T := by
    ext v
    simp
  right_inv T := by
    ext v
    simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

/-- Restriction to a subrepresentation. -/
def homSpaceRestrict (W : Subrepresentation ρ) :
    homSpace π ρ →ₗ[ℂ] homSpace π W.toRepresentation where
  toFun T := ⟨T.1 ∘ₗ W.toSubmodule.subtype, fun k w => T.2 k w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem apply_eq_zero_of_mem_ker_homSpaceRestrict (W : Subrepresentation ρ)
    {T : homSpace π ρ} (hT : T ∈ LinearMap.ker (homSpaceRestrict π W)) {v : V}
    (hv : v ∈ W.toSubmodule) : T.1 v = 0 := by
  rw [LinearMap.mem_ker] at hT
  have h := congrArg (fun S : homSpace π W.toRepresentation => S.1 ⟨v, hv⟩) hT
  simpa [homSpaceRestrict] using h

/-- A map vanishing on the subrepresentation `W` factors through `V ⧸ W`. -/
def homSpaceKerToQuotient (W : Subrepresentation ρ) :
    LinearMap.ker (homSpaceRestrict π W) →ₗ[ℂ] homSpace π W.quotient where
  toFun T := ⟨W.toSubmodule.liftQ T.1.1
    (fun v hv => LinearMap.mem_ker.mpr (apply_eq_zero_of_mem_ker_homSpaceRestrict π W T.2 hv)),
      fun k v => by
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        change W.toSubmodule.liftQ T.1.1 _ (Submodule.Quotient.mk (ρ k v)) = _
        simp only [Submodule.liftQ_apply]
        exact T.1.2 k v⟩
  map_add' _ _ := by
    ext v
    rfl
  map_smul' _ _ := by
    ext v
    rfl

theorem homSpaceKerToQuotient_injective (W : Subrepresentation ρ) :
    Function.Injective (homSpaceKerToQuotient π W) := by
  intro S T h
  have h' := congrArg (fun U : homSpace π W.quotient => U.1) h
  simp only [homSpaceKerToQuotient, LinearMap.coe_mk, AddHom.coe_mk] at h'
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun v => ?_))
  have := LinearMap.congr_fun h' (Submodule.Quotient.mk v)
  simpa only [Submodule.liftQ_apply] using this

/-- **Additivity bound along a subrepresentation.** -/
theorem finiteDimensional_homSpace_and_finrank_le (W : Subrepresentation ρ)
    [FiniteDimensional ℂ (homSpace π W.toRepresentation)]
    [FiniteDimensional ℂ (homSpace π W.quotient)] :
    FiniteDimensional ℂ (homSpace π ρ) ∧
      finrank ℂ (homSpace π ρ) ≤
        finrank ℂ (homSpace π W.toRepresentation) + finrank ℂ (homSpace π W.quotient) := by
  set r := homSpaceRestrict π W
  have hker : FiniteDimensional ℂ (LinearMap.ker r) :=
    FiniteDimensional.of_injective (homSpaceKerToQuotient π W)
      (homSpaceKerToQuotient_injective π W)
  have hfd : FiniteDimensional ℂ (homSpace π ρ) := by
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker r ?_ ?_⟩
    · rw [Submodule.map_top]
      exact IsNoetherian.noetherian _
    · rw [top_inf_eq]
      exact Module.Finite.iff_fg.mp hker
  refine ⟨hfd, ?_⟩
  rw [← LinearMap.finrank_range_add_finrank_ker r]
  exact add_le_add (Submodule.finrank_le _)
    (LinearMap.finrank_le_finrank_of_injective (homSpaceKerToQuotient_injective π W))

end HomSpace

section Continuity

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Continuity of the matrix coefficients `k ↦ φ (ρ k v)` of a representation. -/
def IsCoeffContinuous {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    Prop :=
  ∀ (v : V) (φ : Module.Dual ℂ V), Continuous fun k => φ (ρ k v)

theorem isCoeffContinuous_matrixRep {d : ℕ} {τ : K →* Matrix (Fin d) (Fin d) ℂ}
    (hτ : Continuous τ) : IsCoeffContinuous (KFiniteDual.matrixRep τ) := fun _ φ =>
  (LinearMap.continuous_of_finiteDimensional φ).comp (hτ.matrix_mulVec continuous_const)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

theorem IsCoeffContinuous.toRepresentation (hρ : IsCoeffContinuous ρ)
    (W : Subrepresentation ρ) : IsCoeffContinuous W.toRepresentation := by
  intro w φ
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  have h : (fun k => φ (W.toRepresentation k w)) = fun k => g (ρ k w) := by
    funext k
    rw [← hg]
    rfl
  rw [h]
  exact hρ w g

theorem IsCoeffContinuous.quotient (hρ : IsCoeffContinuous ρ) (W : Subrepresentation ρ) :
    IsCoeffContinuous W.quotient := by
  intro v φ
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    have h : (fun k => φ (W.quotient k (Submodule.Quotient.mk v))) =
        fun k => (φ ∘ₗ W.toSubmodule.mkQ) (ρ k v) := by
      funext k
      rfl
    rw [h]
    exact hρ v _

/-- The matrix representation of `ρ` in a basis `b`. -/
noncomputable def basisMatrixRep {n : ℕ} (b : Basis (Fin n) ℂ V) (ρ : Representation ℂ K V) :
    K →* Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp ρ

omit [TopologicalSpace K] in
theorem basisMatrixRep_apply {n : ℕ} (b : Basis (Fin n) ℂ V) (k : K) (i j : Fin n) :
    basisMatrixRep b ρ k i j = b.repr (ρ k (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply b (ρ k) i j

omit [TopologicalSpace K] in
theorem equivFun_apply_basisMatrixRep {n : ℕ} (b : Basis (Fin n) ℂ V) (k : K) (v : V) :
    b.equivFun (ρ k v) = basisMatrixRep b ρ k *ᵥ b.equivFun v := by
  have h : basisMatrixRep b ρ k = LinearMap.toMatrix b b (ρ k) := by
    ext i j
    rw [basisMatrixRep_apply, LinearMap.toMatrix_apply]
  rw [h, Basis.equivFun_apply, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

theorem continuous_basisMatrixRep {n : ℕ} (b : Basis (Fin n) ℂ V) (hρ : IsCoeffContinuous ρ) :
    Continuous (basisMatrixRep b ρ) := by
  refine continuous_matrix fun i j => ?_
  simp only [basisMatrixRep_apply]
  exact hρ (b j) (b.coord i)

end Continuity

section Bound

variable {K : Type*} [Group K] [TopologicalSpace K] {E : Type*} [AddCommGroup E] [Module ℂ E]
  (π : K → E →ₗ[ℂ] E)

/-- The bound for matrix representations of dimension `n` gives it for every
coefficient-continuous representation of dimension `n`. -/
theorem homSpace_bound_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ K V) (hρ : IsCoeffContinuous ρ) {n : ℕ}
    (hn : finrank ℂ V = n) (C : ℝ)
    (h : ∀ τ : K →* Matrix (Fin n) (Fin n) ℂ, Continuous τ →
      FiniteDimensional ℂ (homSpace π (KFiniteDual.matrixRep τ)) ∧
        (finrank ℂ (homSpace π (KFiniteDual.matrixRep τ)) : ℝ) ≤ C * n) :
    FiniteDimensional ℂ (homSpace π ρ) ∧ (finrank ℂ (homSpace π ρ) : ℝ) ≤ C * n := by
  let b := Module.finBasisOfFinrankEq ℂ V hn
  obtain ⟨hfd, hle⟩ := h (basisMatrixRep b ρ) (continuous_basisMatrixRep b hρ)
  let e := homSpaceEquiv π ρ (KFiniteDual.matrixRep (basisMatrixRep b ρ)) b.equivFun
    (fun k v => equivFun_apply_basisMatrixRep b k v)
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq]; exact hle⟩

/-- **Bound for all continuous matrix representations from the irreducible ones.** -/
theorem homSpace_bound_of_irreducible (C : ℝ)
    (hC : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      Representation.IsIrreducible (KFiniteDual.matrixRep τ) →
        FiniteDimensional ℂ (homSpace π (KFiniteDual.matrixRep τ)) ∧
          (finrank ℂ (homSpace π (KFiniteDual.matrixRep τ)) : ℝ) ≤ C * d) :
    ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (homSpace π (KFiniteDual.matrixRep τ)) ∧
        (finrank ℂ (homSpace π (KFiniteDual.matrixRep τ)) : ℝ) ≤ C * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro τ hτ
  by_cases hirr : Representation.IsIrreducible (KFiniteDual.matrixRep τ)
  · exact hC d τ hτ hirr
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : Subsingleton (homSpace π (KFiniteDual.matrixRep τ)) := by
      refine ⟨fun S T => Subtype.ext (LinearMap.ext fun v => ?_)⟩
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    simp
  set ρ := KFiniteDual.matrixRep τ
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have h' := congrArg Subrepresentation.toSubmodule h
    have : Nontrivial (Fin d → ℂ) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    exact bot_ne_top h'
  obtain ⟨W, hW0, hW1⟩ : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hne⟩⟩
    exact hirr ⟨fun W => (em (W = ⊥)).imp id (hcon W)⟩
  have hW0' : W.toSubmodule ≠ ⊥ := fun h => hW0 (Subrepresentation.toSubmodule_injective h)
  have hW1' : W.toSubmodule ≠ ⊤ := fun h => hW1 (Subrepresentation.toSubmodule_injective h)
  have hsum := Submodule.finrank_quotient_add_finrank W.toSubmodule
  rw [Module.finrank_fin_fun] at hsum
  have h1 : 0 < finrank ℂ W.toSubmodule :=
    Nat.pos_of_ne_zero fun h => hW0' (Submodule.finrank_eq_zero.mp h)
  have h2 : finrank ℂ W.toSubmodule < d := by
    have := Submodule.finrank_lt hW1'
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨hfd1, hle1⟩ := homSpace_bound_of_finrank_eq π W.toRepresentation
    ((isCoeffContinuous_matrixRep hτ).toRepresentation W) rfl C
    (ih _ (by omega))
  obtain ⟨hfd2, hle2⟩ := homSpace_bound_of_finrank_eq π W.quotient
    ((isCoeffContinuous_matrixRep hτ).quotient W) rfl C
    (ih _ (by omega))
  obtain ⟨hfd, hle⟩ := finiteDimensional_homSpace_and_finrank_le π W
  refine ⟨hfd, ?_⟩
  calc (finrank ℂ (homSpace π ρ) : ℝ)
      ≤ (finrank ℂ (homSpace π W.toRepresentation) : ℝ) +
          (finrank ℂ (homSpace π W.quotient) : ℝ) := by exact_mod_cast hle
    _ ≤ C * finrank ℂ W.toSubmodule + C * finrank ℂ ((Fin d → ℂ) ⧸ W.toSubmodule) :=
        add_le_add hle1 hle2
    _ = C * d := by
        rw [← mul_add]
        congr 1
        exact_mod_cast (by omega : finrank ℂ W.toSubmodule +
          finrank ℂ ((Fin d → ℂ) ⧸ W.toSubmodule) = d)

end Bound

section Intertwiners

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

omit [TopologicalSpace G] in
theorem intertwiners_eq_homSpace (π : G →* (E →L[ℂ] E)) (K : Subgroup G) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    intertwiners π K d τ =
      homSpace (fun k : K => (π (k : G) : E →ₗ[ℂ] E)) (KFiniteDual.matrixRep τ) :=
  rfl

/-- **Multiplicity bound for all continuous `K`-types from the irreducible ones.** If
`dim Hom_K(τ, π) ≤ C dim τ` for every continuous irreducible matrix representation `τ` of `K`,
then the same holds for every continuous matrix representation of `K`. -/
theorem intertwiners_bound_of_irreducible (π : G →* (E →L[ℂ] E)) (K : Subgroup G) (C : ℝ)
    (hC : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      Representation.IsIrreducible (KFiniteDual.matrixRep τ) →
        FiniteDimensional ℂ (intertwiners π K d τ) ∧
          (finrank ℂ (intertwiners π K d τ) : ℝ) ≤ C * d)
    (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    FiniteDimensional ℂ (intertwiners π K d τ) ∧
      (finrank ℂ (intertwiners π K d τ) : ℝ) ≤ C * d :=
  homSpace_bound_of_irreducible (fun k : K => (π (k : G) : E →ₗ[ℂ] E)) C hC d τ hτ

end Intertwiners

end Langlands.Archimedean
