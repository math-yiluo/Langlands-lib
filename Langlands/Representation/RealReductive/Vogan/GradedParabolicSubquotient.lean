import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # A parabolic subquotient from a degree-zero Levi embedding -/
set_option autoImplicit false
noncomputable section

namespace Langlands.Archimedean.HarishChandraPair
open Langlands.Automorphic
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

namespace ModuleRep

section Linear
variable {V : Type w} [AddCommGroup V] [Module ℂ V] (D : Module.End ℂ V)

/-- The sum of the positive integral eigenspaces of the grading operator. -/
def positiveGradeSpace : Submodule ℂ V := ⨆ n : ℕ, D.eigenspace ((n : ℂ) + 1)

private theorem degreeZero_disjoint : Disjoint (D.eigenspace 0) (positiveGradeSpace D) := by
  apply (iSupIndep_def.mp D.eigenspaces_iSupIndep 0).mono_right
  refine iSup_le fun n => le_iSup_of_le ((n : ℂ) + 1) (le_iSup_of_le ?_ le_rfl)
  exact_mod_cast Nat.succ_ne_zero n

private theorem preservesGrades (A : Module.End ℂ V) (b : ℕ)
    (ha : ∀ x, D (A x) = A (D x) + (b : ℂ) • A x)
    {x : V} (hx : x ∈ positiveGradeSpace D) : A x ∈ positiveGradeSpace D := by
  refine Submodule.iSup_induction (fun n : ℕ => D.eigenspace ((n : ℂ) + 1))
    (motive := fun y => A y ∈ positiveGradeSpace D) hx ?_ (by simp) ?_
  · intro n y hy
    apply (le_iSup (fun l : ℕ => D.eigenspace ((l : ℂ) + 1)) (n+b))
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [ha, hy, map_smul, ← add_smul, Nat.cast_add, add_right_comm]
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

private theorem degreeZero_retract {U : Type w} [AddCommGroup U] [Module ℂ U]
    (i : U →ₗ[ℂ] V) (hi : Function.Injective i) (hD : ∀ x, D (i x) = 0) :
    ∃ f : V →ₗ[ℂ] U, (∀ x, f (i x) = x) ∧ ∀ x ∈ positiveGradeSpace D, f x = 0 := by
  let S := positiveGradeSpace D
  have hker : LinearMap.ker (S.mkQ.comp i) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : i x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hx
    have hzero : i x ∈ D.eigenspace 0 := by rw [Module.End.mem_eigenspace_iff, hD, zero_smul]
    apply hi
    rw [map_zero]
    exact (Submodule.disjoint_def.mp (degreeZero_disjoint D)) _ hzero hx'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨g.comp S.mkQ, fun x => LinearMap.congr_fun hg x, ?_⟩
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]

end Linear

variable (E Z : ModuleRep.{u,v,w} P) (D : Module.End ℂ E.Space) (i : Z.Space →ₗ[ℂ] E.Space)

/-- A degree-zero Levi copy in a module in which the nilradical acts with degree one. -/
def GradedParabolicEmbedding : Prop :=
  Function.Injective i ∧ (∀ x, D (i x) = 0) ∧
  (∀ k x, i (Z.groupAction k x) = E.groupAction k (i x)) ∧
  (∀ k x, D (E.groupAction k x) = E.groupAction k (D x)) ∧
  ∀ a : L, ∃ l n : Module.End ℂ E.Space, E.lieAction a = l + n ∧
    (∀ x, l (i x) = i (Z.lieAction a x)) ∧
    (∀ x, D (l x) = l (D x)) ∧ (∀ x, D (n x) = n (D x) + n x)

/-- The inflated Levi module is a quotient of a pair submodule of the original module. -/
def GradedParabolicSubquotientStatement : Prop :=
  GradedParabolicEmbedding E Z D i →
  ∃ (W : ModuleRep.{u,v,w} P) (j : W.Space →ₗ[ℂ] E.Space) (q : W.Space →ₗ[ℂ] Z.Space),
    W.Intertwines E j ∧ Function.Injective j ∧ W.Intertwines Z q ∧ Function.Surjective q ∧
    LinearMap.range j = LinearMap.range i ⊔ positiveGradeSpace D

theorem gradedParabolicSubquotient : GradedParabolicSubquotientStatement E Z D i := by
  rintro ⟨hi, hD, hk, hkc, hL⟩
  obtain ⟨f, hf, hf'⟩ := degreeZero_retract D i hi hD
  let S := positiveGradeSpace D
  let U := LinearMap.range i ⊔ S
  have hdecomp (x : E.Space) (hx : x ∈ U) : ∃ z, ∃ y ∈ S, x = i z + y ∧ f x = z := by
    obtain ⟨_, ⟨z, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨z, y, hy, rfl, by rw [map_add, hf, hf' y hy, add_zero]⟩
  have hadd (z : Z.Space) (y : E.Space) (hy : y ∈ S) :
      i z + y ∈ U ∧ f (i z + y) = z :=
    ⟨Submodule.mem_sup.mpr ⟨_, ⟨z, rfl⟩, y, hy, rfl⟩, by rw [map_add, hf, hf' y hy, add_zero]⟩
  have hK (k : K) (x : E.Space) (hx : x ∈ U) :
      E.groupAction k x ∈ U ∧ f (E.groupAction k x) = Z.groupAction k (f x) := by
    obtain ⟨z, y, hy, rfl, hz⟩ := hdecomp x hx
    rw [hz, map_add, ← hk]
    exact hadd _ _ (preservesGrades D _ 0 (fun x => by simp [hkc]) hy)
  have hA (a : L) (x : E.Space) (hx : x ∈ U) :
      E.lieAction a x ∈ U ∧ f (E.lieAction a x) = Z.lieAction a (f x) := by
    obtain ⟨z, y, hy, rfl, hz⟩ := hdecomp x hx
    obtain ⟨l, n, ha, hl, hlc, hn⟩ := hL a
    have hny : n (i z) ∈ S := by
      apply (le_iSup (fun k : ℕ => D.eigenspace ((k : ℂ) + 1)) 0)
      rw [Module.End.mem_eigenspace_iff, hn, hD, map_zero, zero_add, Nat.cast_zero, zero_add, one_smul]
    rw [hz, map_add, ha, LinearMap.add_apply, hl, LinearMap.add_apply, add_assoc]
    exact hadd _ _ (S.add_mem hny (S.add_mem
      (preservesGrades D l 0 (fun x => by simp [hlc]) hy)
      (preservesGrades D n 1 (fun x => by simp [hn]) hy)))
  have hU : PlaceComponent.IsStable E.groupAction E.lieAction U :=
    ⟨fun k x hx => (hK k x hx).1, fun a x hx => (hA a x hx).1⟩
  let W : ModuleRep.{u,v,w} P :=
    { Space := U
      groupAction := PlaceComponent.restrictCompact hU
      lieAction := PlaceComponent.restrictLie hU
      isGKModule := isGKModule_restrict P hU E.isGKModule }
  refine ⟨W, U.subtype, f.comp U.subtype, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, U.subtype_injective,
    ⟨fun k x => (hK k x.val x.property).2, fun a x => (hA a x.val x.property).2⟩, ?_, U.range_subtype⟩
  intro z
  exact ⟨⟨i z, (show LinearMap.range i ≤ U from le_sup_left) ⟨z, rfl⟩⟩, hf z⟩

#check GradedParabolicSubquotientStatement
end ModuleRep
end Langlands.Archimedean.HarishChandraPair
