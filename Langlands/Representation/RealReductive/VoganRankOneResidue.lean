import Langlands.Representation.RealReductive.VoganRankOneShift

/-! # Residues in the localization at the opposite root -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open VectorLocalization
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} {W : ModuleRep.{u,v,w} P}
  [FiniteDimensional ℂ M]

namespace RootString
variable (r : RootString i D W) (h : Hyperplane i D)
local notation "A" => ModuleRep.Space (h.coinduced W)
local notation "T" => r.lower h
local notation "B" => VectorLocalization (T)

/-- Residue of a fraction with denominator of specified degree. -/
def numeratorMap : ℕ → (A) →ₗ[ℂ] W.Space
  | 0 => 0
  | n+1 => (h.counit W).comp (r.undo h ^ n)

theorem numeratorMap_succ (n : ℕ) (x : A) :
    r.numeratorMap h (n+1) ((T) x) = r.numeratorMap h n x := by
  cases n with
  | zero => exact r.lower_zero h x
  | succ n =>
    change h.counit W ((r.undo h ^ (n+1)) ((T) x)) = _
    rw [pow_succ,Module.End.mul_apply,r.undo_lower]; rfl

/-- The coefficient of the simple pole. -/
def residue : (B) →ₗ[ℂ] W.Space :=
  descend (T) (r.numeratorMap h) (r.numeratorMap_succ h)

theorem residue_regular (x : A) : r.residue h (frac (T) 0 x) = 0 :=
  descend_frac (T) (r.numeratorMap h) (r.numeratorMap_succ h) 0 x

theorem residue_simple (x : A) : r.residue h (frac (T) 1 x) = h.counit W x :=
  descend_frac (T) (r.numeratorMap h) (r.numeratorMap_succ h) 1 x

theorem regular_vanish (x : A) (n : ℕ) :
    r.residue h ((op (T) ^ n) (frac (T) 0 x)) = 0 := by
  induction n generalizing x with
  | zero => exact r.residue_regular h x
  | succ n ih => rw [pow_succ,Module.End.mul_apply,op_frac,ih]

variable [FiniteDimensional ℂ W.Space]

/-- A pure pole of order `n+1`. -/
def pole (n : ℕ) : W.Space →ₗ[ℂ] (B) := (frac (T) (n+1)).comp (h.axis W 0)

theorem residue_pole (x : W.Space) : r.residue h (r.pole h 0 x) = x :=
  (r.residue_simple h _).trans (h.counit_axis W x)

theorem residue_pole_succ (n : ℕ) (x : W.Space) :
    r.residue h (r.pole h (n+1) x) = 0 := by
  rw [pole,LinearMap.comp_apply,residue,descend_frac,numeratorMap,LinearMap.comp_apply,
    pow_succ,Module.End.mul_apply,r.undo_axis,map_zero,map_zero]

theorem op_pole (n : ℕ) (x : W.Space) :
    op (T) (r.pole h n x) = frac (T) n (h.axis W 0 x) := by
  rw [pole,LinearMap.comp_apply,op_frac,frac_succ]

theorem op_pole_succ (n : ℕ) (x : W.Space) :
    op (T) (r.pole h (n+1) x) = r.pole h n x := r.op_pole h (n+1) x

@[elab_as_elim] theorem fraction_induction {p : (B) → Prop} (z : B)
    (reg : ∀ x, p (frac (T) 0 x)) (pol : ∀ n x, p (r.pole h n x))
    (add : ∀ x y, p x → p y → p (x+y)) : p z := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n generalizing x with
  | zero => exact reg x
  | succ n ih =>
    rw [← r.lower_undo h x,map_add,frac_succ]
    exact add _ _ (ih _) (pol n _)

theorem regular_of_vanish (z : B) (hz : ∀ n : ℕ, r.residue h ((op (T) ^ n) z) = 0) :
    ∃ x, frac (T) 0 x = z := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n generalizing x with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    have ho : op (T) (frac (T) (n+1) x) = frac (T) n x := by rw [op_frac,frac_succ]
    obtain ⟨y,hy⟩ := ih x (fun m => by
      simpa only [pow_succ,Module.End.mul_apply,ho] using hz (m+1))
    have e : frac (T) 1 y = frac (T) (n+1) x := by
      apply (op_bijective (T)).1
      rw [ho,op_frac,frac_succ,hy]
    have ey : h.counit W y = 0 := by rw [← r.residue_simple,e]; exact hz 0
    obtain ⟨a,ha⟩ := (r.exact h y).mp ey
    subst y
    rw [frac_succ] at e
    exact ⟨_,e⟩

theorem pole_vanish (x : W.Space) (n : ℕ) :
    r.residue h ((op (T) ^ (n+1)) (r.pole h 0 x)) = 0 := by
  rw [pow_succ,Module.End.mul_apply,r.op_pole,r.regular_vanish]

/-- Prescribe the residues after all powers of the denominator. -/
theorem exists_residues (f : ℕ → W.Space) (N : ℕ) (hf : ∀ n, N ≤ n → f n = 0) :
    ∃ z : B, ∀ n : ℕ, r.residue h ((op (T) ^ n) z) = f n := by
  induction N generalizing f with
  | zero => exact ⟨0,fun n => by rw [map_zero,map_zero,hf n (Nat.zero_le n)]⟩
  | succ N ih =>
    obtain ⟨z,hz⟩ := ih (tail W f) fun n hn => hf (n+1) (Nat.succ_le_succ hn)
    refine ⟨shift (T) z + r.pole h 0 (f 0 - r.residue h (shift (T) z)),?_⟩
    intro n
    cases n with
    | zero => rw [pow_zero,Module.End.one_apply,map_add,r.residue_pole,add_sub_cancel]
    | succ n =>
      rw [map_add,map_add,r.pole_vanish,add_zero,pow_succ,Module.End.mul_apply,op_shift,hz]
      rfl

end RootString
end Langlands.Archimedean.HarishChandraPair.Hyperplane
