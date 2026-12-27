import Langlands.Endoscopy.Weighted.ToralMonodromyCharacters
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Integral degrees of cocharacter coinvariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard Representation Module

section Bidual
variable {M : Type*} [AddCommGroup M]

private theorem torsion_le_kernel (f : Dual ℤ M) : Submodule.torsion ℤ M ≤ LinearMap.ker f := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
  change (a : ℤ) • x = 0 at ha
  have h : (a : ℤ) • f x = 0 := by rw [← map_smul, ha, map_zero]
  exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero a.property)

variable (M) [Module.Finite ℤ M]

/-- Evaluation of integral linear forms on a finitely generated abelian group is onto
its double dual. -/
theorem eval_surjective : Function.Surjective (Dual.eval ℤ M) := by
  let N := Submodule.torsion ℤ M
  intro F
  obtain ⟨z, hz⟩ := (bijective_dual_eval ℤ (M ⧸ N)).surjective (F.comp N.mkQ.dualMap)
  obtain ⟨x, rfl⟩ := N.mkQ_surjective z
  refine ⟨x, LinearMap.ext fun f => ?_⟩
  let l := N.liftQ f (torsion_le_kernel f)
  have he : N.mkQ.dualMap l = f := by ext; rfl
  have h := LinearMap.congr_fun hz l
  change l (N.mkQ x) = F (N.mkQ.dualMap l) at h
  rw [he] at h
  exact h

/-- Integral linear forms detect the full quotient by torsion. -/
theorem ker_eval : LinearMap.ker (Dual.eval ℤ M) = Submodule.torsion ℤ M := by
  let N := Submodule.torsion ℤ M
  apply le_antisymm
  · intro x hx
    have he : Dual.eval ℤ M x = 0 := hx
    have h : N.mkQ x = 0 := by
      apply (bijective_dual_eval ℤ (M ⧸ N)).injective
      rw [map_zero]
      exact LinearMap.ext fun l => LinearMap.congr_fun he (l.comp N.mkQ)
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  · intro x hx
    exact LinearMap.ext fun f => torsion_le_kernel f hx

end Bidual

variable {D : BasedDatum} {G : Type*} [Group G] (m : G →* D.datum.Aut)

/-- The lattice of integral weights fixed by monodromy. -/
def fixedWeights : Submodule ℤ D.X where
  carrier := {x | ∀ g, (m g).weightEquiv x = x}
  zero_mem' _ := map_zero _
  add_mem' h k g := (map_add _ _ _).trans (congrArg₂ (· + ·) (h g) (k g))
  smul_mem' a _ h g := (map_smul _ _ _).trans (congrArg (a • ·) (h g))

private theorem transpose (g : G) (x : D.X) (y : D.Y) :
    D.datum.toLinearMap ((m g).weightEquiv x) y =
      D.datum.toLinearMap x ((m g).coweightEquiv y) :=
  LinearMap.congr_fun ((m g).toHom.weight_coweight_transpose_apply _ _ y) x

/-- Descend the pairing with a fixed weight to the cocharacter quotient. -/
def weightForm (x : fixedWeights m) : Dual ℤ (Classes m) :=
  Coinvariants.lift (LocalDuality.cocharacterAction m) (D.datum.toLinearMap x.val) (by
    intro g
    apply LinearMap.ext
    intro y
    have h := transpose m g x.val ((m g).coweightEquiv.symm y)
    rw [x.property g, LinearEquiv.apply_symm_apply] at h
    exact h)

theorem weightForm_project (x : fixedWeights m) (y : D.Y) :
    weightForm m x (project m y) = D.datum.toLinearMap x.val y := rfl

private theorem weightForm_bijective : Function.Bijective (weightForm m) := by
  constructor
  · intro x z he
    apply Subtype.ext
    apply D.datum.toPerfPair.injective
    exact LinearMap.ext fun y => LinearMap.congr_fun he (project m y)
  · intro f
    obtain ⟨x, hx⟩ := D.datum.toPerfPair.surjective (f.comp (project m))
    have e (y : D.Y) : D.datum.toLinearMap x y = f (project m y) := LinearMap.congr_fun hx y
    have hfix : x ∈ fixedWeights m := by
      intro g
      apply D.datum.toPerfPair.injective
      apply LinearMap.ext
      intro y
      change D.datum.toLinearMap ((m g).weightEquiv x) y = D.datum.toLinearMap x y
      rw [transpose, e, e]
      have h := Coinvariants.mk_self_apply (LocalDuality.cocharacterAction m) g ((m g).coweightEquiv y)
      change project m ((m g).coweightEquiv.symm ((m g).coweightEquiv y)) =
        project m ((m g).coweightEquiv y) at h
      rw [LinearEquiv.symm_apply_apply] at h
      rw [h]
    refine ⟨⟨x, hfix⟩, LinearMap.ext fun z => ?_⟩
    obtain ⟨y, rfl⟩ := project_surjective m z
    exact e y

/-- The integral dual of the cocharacter coinvariants is the lattice of invariant weights. -/
def weightFormEquiv : fixedWeights m ≃ₗ[ℤ] Dual ℤ (Classes m) :=
  LinearEquiv.ofBijective
    { toFun := weightForm m
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro w
        obtain ⟨y, rfl⟩ := project_surjective m w
        exact LinearMap.congr_fun (map_add D.datum.toLinearMap x.val z.val) y
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro w
        obtain ⟨y, rfl⟩ := project_surjective m w
        exact LinearMap.congr_fun (map_smul D.datum.toLinearMap a x.val) y }
    (weightForm_bijective m)

/-- Integral degree, evaluated on all invariant weights. -/
def degree : Classes m →ₗ[ℤ] Dual ℤ (fixedWeights m) :=
  (weightFormEquiv m).dualMap.toLinearMap.comp (Dual.eval ℤ (Classes m))

theorem degree_project (y : D.Y) (x : fixedWeights m) :
    degree m (project m y) x = D.datum.toLinearMap x.val y := rfl

theorem classes_finite : Module.Finite ℤ (Classes m) :=
  Module.Finite.of_surjective (project m) (project_surjective m)

attribute [local instance] classes_finite

theorem degree_surjective : Function.Surjective (degree m) :=
  (weightFormEquiv m).dualMap.surjective.comp (eval_surjective (Classes m))

theorem ker_degree : LinearMap.ker (degree m) = Submodule.torsion ℤ (Classes m) := by
  rw [← ker_eval]
  ext z
  exact (weightFormEquiv m).dualMap.map_eq_zero_iff

theorem finite_ker_degree : Finite (LinearMap.ker (degree m)) := by
  rw [ker_degree]
  exact Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion

end Langlands.Endoscopy.Weighted.ToralMonodromy
