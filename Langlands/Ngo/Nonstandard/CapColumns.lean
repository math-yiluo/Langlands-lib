import Langlands.Ngo.Nonstandard.CapLiftSpace

/-! # Assembling cap morphisms between successive columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

universe u v w
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace Langlands.Ngo.Nonstandard

variable {C : Type*} [Category* C] [Preadditive C] {R : C} {K : ℤ → C}

/-- A finite sum indexed by the perverse degrees, retaining zero columns
outside the finite set. The objects are unshifted. -/
def IsColumnSum (r : ∀ n, Retract (K n) R) : Prop :=
  (∀ n m, n ≠ m → (r n).i ≫ (r m).r = 0) ∧
  ∃ s : Finset ℤ, (∀ n, n ∉ s → (r n).i = 0) ∧ ∑ n ∈ s, (r n).r ≫ (r n).i = 𝟙 R

namespace IsColumnSum
variable {r : ∀ n, Retract (K n) R}

/-- Assemble any family of degree minus one maps into a single endomorphism. -/
theorem exists_end (sum : IsColumnSum r) (f : ∀ n, K n ⟶ K (n - 1)) :
    ∃ u : End R, ∀ n, (r n).i ≫ u.asHom = f n ≫ (r (n - 1)).i := by
  obtain ⟨orth, s, outside, _⟩ := sum
  refine ⟨End.of (∑ n ∈ s, (r n).r ≫ f n ≫ (r (n - 1)).i), fun n => ?_⟩
  change (r n).i ≫ (∑ m ∈ s, (r m).r ≫ f m ≫ (r (m - 1)).i) = _
  rw [Preadditive.comp_sum, Finset.sum_eq_single n]
  · rw [Retract.retract_assoc]
  · intro m _ h
    rw [← Category.assoc, orth n m h.symm, zero_comp]
  · intro h
    rw [outside n h, zero_comp]

variable {F : Type u} [Field F] (G : C ⥤ ModuleCat.{v} F) [G.Additive]
    {M : ℤ → Type w} [∀ n, AddCommGroup (M n)] [∀ n, Module F (M n)]
    (a : ∀ n, G.obj (K n) ≃ₗ[F] M n)

/-- Map the module direct sum into the evaluation of the sum in the heart. -/
def assemble (r : ∀ n, Retract (K n) R) : (⨁ n, M n) →ₗ[F] G.obj R :=
  DirectSum.toModule F _ _ fun n => (G.map (r n).i).hom.comp (a n).symm.toLinearMap

omit [Preadditive C] [G.Additive] in
theorem assemble_lof (n : ℤ) (z : M n) :
    assemble G a r (DirectSum.lof F ℤ M n z) = (G.map (r n).i).hom ((a n).symm z) := by
  rw [assemble, DirectSum.toModule_lof]
  rfl

theorem project_assemble (sum : IsColumnSum r) (n : ℤ) (z : ⨁ n, M n) :
    (G.map (r n).r).hom (assemble G a r z) = (a n).symm (z n) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, DFinsupp.add_apply, map_add]
  | of m z =>
    change (G.map (r n).r).hom (assemble G a r (DirectSum.lof F ℤ M m z)) = _
    rw [assemble_lof, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← G.map_comp]
    by_cases h : m = n
    · subst m
      rw [Retract.retract, G.map_id, DirectSum.of_eq_same]
      rfl
    · rw [sum.1 m n h, G.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

/-- Evaluation of a finite column decomposition is a module direct sum. -/
theorem bijective_assemble (sum : IsColumnSum r) : Function.Bijective (assemble G a r) := by
  constructor
  · intro x y h
    refine DFinsupp.ext fun n => (a n).symm.injective ?_
    rw [← project_assemble G a sum, ← project_assemble G a sum, h]
  · obtain ⟨_, s, _, total⟩ := sum
    intro z
    refine ⟨∑ n ∈ s, DirectSum.lof F ℤ M n (a n ((G.map (r n).r).hom z)), ?_⟩
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (congrArg G.map total)) z
    rw [G.map_sum, G.map_id, ModuleCat.hom_sum, LinearMap.sum_apply] at h
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) h
    rw [assemble_lof, LinearEquiv.symm_apply_apply, G.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply]

/-- Coordinates from the individual column identifications. -/
def coordinates (sum : IsColumnSum r) : G.obj R ≃ₗ[F] ⨁ n, M n :=
  (LinearEquiv.ofBijective (assemble G a r) (bijective_assemble G a sum)).symm

theorem coordinates_apply (sum : IsColumnSum r) (z : G.obj R) (n : ℤ) :
    coordinates G a sum z n = a n ((G.map (r n).r).hom z) := by
  obtain ⟨x, rfl⟩ := (bijective_assemble G a sum).surjective z
  rw [project_assemble G a sum, LinearEquiv.apply_symm_apply]
  exact congrArg (fun t : ⨁ n, M n => t n) ((coordinates G a sum).apply_symm_apply x)

theorem coordinates_in (sum : IsColumnSum r) (n : ℤ) (z : G.obj (K n)) :
    coordinates G a sum ((G.map (r n).i).hom z) = DirectSum.lof F ℤ M n (a n z) := by
  apply (coordinates G a sum).eq_symm_apply.mp
  change _ = assemble G a r _
  rw [assemble_lof, LinearEquiv.symm_apply_apply]

/-- A single calculation on each column identifies the operator on the
whole evaluation. -/
theorem coordinates_end (sum : IsColumnSum r) {u : End R} {f : ∀ n, K n ⟶ K (n - 1)}
    (col : ∀ n, (r n).i ≫ u.asHom = f n ≫ (r (n - 1)).i)
    (D : Module.End F (⨁ n, M n))
    (cell : ∀ n z, D (DirectSum.lof F ℤ M n (a n z)) =
      DirectSum.lof F ℤ M (n - 1) (a (n - 1) ((G.map (f n)).hom z))) (z : G.obj R) :
    coordinates G a sum ((G.map u.asHom).hom z) = D (coordinates G a sum z) := by
  obtain ⟨x, rfl⟩ := (bijective_assemble G a sum).surjective z
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
  | of n x =>
    change coordinates G a sum ((G.map u.asHom).hom (assemble G a r (DirectSum.lof F ℤ M n x))) =
      D (coordinates G a sum (assemble G a r (DirectSum.lof F ℤ M n x)))
    rw [assemble_lof, coordinates_in, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← G.map_comp, col, G.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      coordinates_in, cell]

end IsColumnSum
end Langlands.Ngo.Nonstandard
