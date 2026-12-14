import Langlands.Representation.RealReductive.CartanTraceDifferential
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeTensor
import Langlands.Representation.CompactFiniteTensorRepresentation
import Langlands.Representation.Classification.FiniteIndexSocle

/-! # Reduction of highest weight spaces to irreducible compact submodules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module FiniteVectors
open Langlands.Representation (HasContinuousFiniteOrbits)
open Langlands.LinearAlgebra (projection_commute_of_invariant)

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {ν : 𝔱 →ₗ[ℝ] ℂ}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : Representation ℂ R.maximalCompact V}
  {E : Type z} [AddCommGroup E] [Module ℂ E]
  {δ : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E} {τ : Representation ℂ R.maximalCompact E}

/-- Differentiation of a compact intertwiner by scalar matrix coefficients. -/
theorem IsKTypeDifferential.intertwine_lie (hτ : R.IsKTypeDifferential τ δ)
    (hσ : R.IsKTypeDifferential σ d) (T : τ.IntertwiningMap σ) (Y : R.kAlgebra) (x : E) :
    T (δ Y x) = d Y (T x) := by
  let S : Submodule ℂ R.kAlgebra := {
    carrier := {Z | T (δ Z x) = d Z (T x)}
    add_mem' := fun {X Y} hX hY => by
      change T (δ (X + Y) x) = d (X + Y) (T x)
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hX, hY]
    zero_mem' := by simp
    smul_mem' := fun c Z hZ => by
      change T (δ (c • Z) x) = d (c • Z) (T x)
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hZ] }
  refine (mem_of_forall_isPairTangent (R := R) (S := S) ?_ Y : Y ∈ S)
  intro γ X hX
  change T (δ X x) = d X (T x)
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  exact (hτ.2 γ X hX x (ℓ.comp T.toLinearMap)).unique
    ((hσ.2 γ X hX (T x) ℓ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrArg ℓ (T.isIntertwining τ σ (γ s) x)))

variable (hσ : R.IsKTypeDifferential σ d)

/-- Restrict the differential to a subrepresentation of the compact action. -/
def IsKTypeDifferential.subaction (hσ : R.IsKTypeDifferential σ d) (S : Subrepresentation σ) :
    R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule :=
  restrictLieHom d S.toSubmodule fun Y _ hx =>
    hσ.apply_mem (fun k _ h => S.apply_mem_toSubmodule k h) Y hx

theorem IsKTypeDifferential.subaction_spec (hσ : R.IsKTypeDifferential σ d)
    (S : Subrepresentation σ) : R.IsKTypeDifferential S.toRepresentation (hσ.subaction S) :=
  hσ.restrict S.toSubmodule (fun k _ h => S.apply_mem_toSubmodule k h)

variable [ConnectedSpace G]

include hσ in
/-- To contain every highest vector of a fixed weight, a subspace need only
contain the highest vectors in the finite-dimensional irreducible summands. -/
theorem compactHighest_le_of_simple (hf : ∀ x, IsFiniteVector σ x) (P : Submodule ℂ V)
    (hP : ∀ (S : Subrepresentation σ) [FiniteDimensional ℂ S.toSubmodule],
      IsIrreducibleLieRepresentation (hσ.subaction S) → ∀ x : S.toSubmodule,
      x ∈ R.compactCartanKHighestWeightSpace ht Δ (hσ.subaction S) ν → (x : V) ∈ P) :
    R.compactCartanKHighestWeightSpace ht Δ d ν ≤ P := by
  classical
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : σ.IsSemisimpleRepresentation := HasContinuousFiniteOrbits.isSemisimple ⟨hf, hσ.1⟩
  let H := R.compactCartanKHighestWeightSpace ht Δ d ν
  suffices h : ∀ n : ℕ, ∀ U : Subrepresentation σ, FiniteDimensional ℂ U.toSubmodule →
      finrank ℂ U.toSubmodule = n → ∀ x ∈ U, x ∈ H → x ∈ P by
    exact fun x hx => h _ (orbitSubrepresentation σ x) (hf x) rfl x (self_mem_orbitSpan σ x) hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hdim x hx hxH
    by_cases hx0 : x = 0
    · rw [hx0]; exact P.zero_mem
    by_cases hA : IsAtom U
    · have hI : U.toRepresentation.IsIrreducible :=
        Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hA
      let y : U.toSubmodule := ⟨x, hx⟩
      have : Nontrivial U.toSubmodule := nontrivial_of_ne y 0 (fun h => hx0 (congrArg Subtype.val h))
      have hi := (hσ.subaction_spec U).irreducible_lie ht (fun T hT => by
        let B : Subrepresentation U.toRepresentation := ⟨T, fun k _ => hT k _⟩
        exact (eq_bot_or_eq_top B).imp (congrArg Subrepresentation.toSubmodule)
          (congrArg Subrepresentation.toSubmodule))
      refine hP U hi y ?_
      obtain ⟨hw, hk⟩ := (R.mem_compactCartanKHighestWeightSpace ht).mp hxH
      exact (R.mem_compactCartanKHighestWeightSpace ht).mpr
        ⟨fun Y => Subtype.ext (hw Y), fun α hα Y hY => Subtype.ext (hk α hα Y hY)⟩
    have hub : U ≠ ⊥ := fun h => hx0 (show x ∈ (⊥ : Subrepresentation σ) by rwa [← h])
    obtain ⟨S, hsu, hs⟩ : ∃ S : Subrepresentation σ, S < U ∧ S ≠ ⊥ := by
      by_contra! h
      exact hA ⟨hub, h⟩
    obtain ⟨T, hST⟩ := exists_isCompl S
    have hcomp : IsCompl S.toSubmodule T.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.inf_eq_bot),
        codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.sup_eq_top)⟩
    have htu : T ⊓ U < U := by
      refine lt_of_le_not_ge inf_le_right fun hu => hs ?_
      exact le_bot_iff.mp ((le_inf le_rfl (hsu.le.trans (hu.trans inf_le_left))).trans
        hST.disjoint.le_bot)
    have hrec (B : Subrepresentation σ) (hb : B < U) : ∀ z ∈ B, z ∈ H → z ∈ P := by
      have hlt : B.toSubmodule < U.toSubmodule := ⟨hb.le, fun h => hb.not_ge h⟩
      exact ih _ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hdim) B
        (Submodule.finiteDimensional_of_le hlt.le) rfl
    let p := S.toSubmodule.projection T.toSubmodule hcomp
    have hp (Y : R.kAlgebra) (z : V) : p (d Y z) = d Y (p z) :=
      projection_commute_of_invariant hcomp (d Y)
        (fun _ hz => hσ.apply_mem (fun k _ h => S.apply_mem_toSubmodule k h) Y hz)
        (fun _ hz => hσ.apply_mem (fun k _ h => T.apply_mem_toSubmodule k h) Y hz) z
    have hpH : p x ∈ H := R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht hp hxH
    have hps : p x ∈ S := S.toSubmodule.projection_apply_mem hcomp x
    have ht' : x - p x ∈ T ⊓ U := by
      refine ⟨?_, U.toSubmodule.sub_mem hx (hsu.le hps)⟩
      rw [← Submodule.projection_eq_self_sub_projection hcomp]
      exact T.toSubmodule.projection_apply_mem hcomp.symm x
    exact sub_add_cancel x (p x) ▸ P.add_mem (hrec _ htu _ ht' (H.sub_mem hxH hpH)) (hrec _ hsu _ hps hpH)

variable [FiniteDimensional ℂ E]

/-- Evaluation on a highest vector of an irreducible compact type identifies
the compact intertwiner space with the corresponding highest space of any
locally finite target with a compatible differential. -/
def compactHighestEvaluation (hd : R.IsPositiveSystem 𝔱 Δ)
    (hτ : R.IsKTypeDifferential τ δ) (hi : IsIrreducibleLieRepresentation δ)
    {x : E} (hx : x ≠ 0) (hw : x ∈ R.compactCartanKHighestWeightSpace ht Δ δ ν)
    (hf : ∀ y, IsFiniteVector σ y) :
    τ.IntertwiningMap σ ≃ₗ[ℂ] R.compactCartanKHighestWeightSpace ht Δ d ν := by
  let f : τ.IntertwiningMap σ →ₗ[ℂ] V := {
    toFun T := T x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let H := R.compactCartanKHighestWeightSpace ht Δ d ν
  have hmem (T : τ.IntertwiningMap σ) : f T ∈ H :=
    R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht
      (j := T.toLinearMap) (hτ.intertwine_lie hσ T) hw
  refine LinearEquiv.ofBijective (f.codRestrict H hmem) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro T hT
    have hker : LinearMap.ker T.toLinearMap = ⊤ := by
      refine (hi.2 _ ?_).resolve_left ((Submodule.ne_bot_iff _).mpr
        ⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hT), hx⟩)
      intro Y y hy
      change T (δ Y y) = 0
      rw [hτ.intertwine_lie hσ, show T y = 0 from hy, map_zero]
    exact Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp hker)
  · have hle : H ≤ LinearMap.range f := by
      refine compactHighest_le_of_simple ht hσ hf _ ?_
      intro S hS hI y hy
      by_cases hy0 : y = 0
      · rw [hy0]; exact Submodule.zero_mem _
      obtain ⟨e, he, hj⟩ := R.exists_equiv_of_matching_compactCartanKHighestWeight ht hd
        δ (hσ.subaction S) hi hI hx hy0 hw hy
      let j := S.toSubmodule.subtype.comp e.toLinearMap
      have hj' (Y : R.kAlgebra) (v : E) : j (δ Y v) = d Y (j v) :=
        congrArg Subtype.val (hj Y v)
      let T : τ.IntertwiningMap σ := {
        toLinearMap := j
        isIntertwining' k := LinearMap.ext (hτ.intertwine ht hσ j hj' k) }
      exact ⟨T, congrArg Subtype.val he⟩
    intro y
    obtain ⟨T, hT⟩ := hle y.property
    exact ⟨T, Subtype.ext hT⟩

end Langlands.RealReductive.RealReductiveGroup
