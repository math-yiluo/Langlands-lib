import Langlands.Representation.RealReductive.HarishChandraWordSeparation
import Langlands.Representation.RealReductive.TracePowerContraction
import Langlands.Representation.Character.CompressedTrace

/-! # Primary composition factors from compressed traces -/

noncomputable section

open Langlands.CharacterSeparation
open _root_.Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive

open private exists_idempotent_multiple from Langlands.Representation.RealReductive.TracePowerContraction

open scoped _root_.Algebra in
/-- The positive power traces detect nilpotence on a finite-dimensional complex space. -/
theorem isNilpotent_of_complex_power_traces {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V}
    (h : ∀ n : ℕ, LinearMap.trace ℂ V (T ^ (n + 1)) = 0) : IsNilpotent T := by
  have hz (y : ℂ[T]) : LinearMap.trace ℂ V (T * (y : Module.End ℂ V)) = 0 := by
    obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval ℂ T y
    rw [← hp]
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul (aeval T), aeval_C, map_pow, aeval_X,
        ← Algebra.smul_def, mul_smul_comm, ← pow_succ', map_smul, h, smul_zero]
  let B := ℂ[T]
  let : IsArtinianRing B := isArtinian_of_tower ℂ inferInstance
  let t : B := ⟨T, Algebra.self_mem_adjoin_singleton ℂ T⟩
  obtain ⟨y,n,he,hn⟩ := exists_idempotent_multiple B t
  have he' : IsIdempotentElem (T * (y : Module.End ℂ V)) :=
    congrArg (fun z : B => (z : Module.End ℂ V)) he.eq
  have he0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he' (hz y)
  have heq : T ^ n * (T * (y : Module.End ℂ V)) = T ^ n :=
    congrArg (fun z : B => (z : Module.End ℂ V)) hn
  rw [he0, mul_zero] at heq
  exact ⟨n, heq.symm⟩

namespace GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

local notation "Words" => FreeAlgebra ℂ (R.maximalCompact ⊕ R.complexLieAlgebra)

/-- A finite-rank operator factored through a finite-dimensional space whose
restriction to each finite-dimensional subspace is given by a polynomial in
the compact and infinitesimal operators. -/
structure WordCompression (X : GKModule.{u,v,w} R) where
  Space : Type w
  [addCommGroup : AddCommGroup Space]
  [complexModule : Module ℂ Space]
  [finite : FiniteDimensional ℂ Space]
  i : Space →ₗ[ℂ] X.Space
  p : X.Space →ₗ[ℂ] Space
  interpolate : ∀ W : Submodule ℂ X.Space, FiniteDimensional ℂ W →
    ∃ b : Words, ∀ y ∈ W, X.wordAction b y = i (p y)

attribute [instance] WordCompression.addCommGroup WordCompression.complexModule WordCompression.finite

variable {X : GKModule.{u,v,w} R} {S : GKModule.{u,v,w'} R}

namespace WordCompression

variable (P : X.WordCompression)

/-- The trace of the compressed word operator. -/
def trace (a : Words) : ℂ := compressedTrace P.i P.p (X.wordAction a)

theorem mem (U : X.StableLattice) (x : X.Space) (hx : x ∈ U.val) : P.i (P.p x) ∈ U.val := by
  obtain ⟨b,hb⟩ := P.interpolate (Submodule.span ℂ {x}) inferInstance
  rw [← hb x (Submodule.subset_span (by simp))]
  exact wordAction_mem U b hx

theorem nilpotent_of_trace_mul_eq_zero (a : Words)
    (h : ∀ b : Words, P.trace (b * a) = 0) : IsNilpotent ((P.i.comp P.p) * X.wordAction a) := by
  let Z := X.wordAction a
  let M : Module.End ℂ P.Space := P.p.comp (Z.comp P.i)
  obtain ⟨c,hc⟩ := P.interpolate (LinearMap.range (Z.comp P.i)) (LinearMap.finiteDimensional_range _)
  have hit (n : ℕ) (v : P.Space) :
      X.wordAction ((a * c) ^ n * a) (P.i v) = Z (P.i ((M ^ n) v)) := by
    induction n with
    | zero => simp [Z]
    | succ n ih =>
      rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply, ih, map_mul, Module.End.mul_apply,
        hc (Z (P.i ((M ^ n) v))) ⟨(M ^ n) v, rfl⟩, pow_succ', Module.End.mul_apply]
      rfl
  have hnil : IsNilpotent M := by
    apply isNilpotent_of_complex_power_traces
    intro n
    have he : M ^ (n+1) = P.p.comp ((X.wordAction ((a*c) ^ n * a)).comp P.i) := by
      ext v
      rw [pow_succ', Module.End.mul_apply]
      exact congrArg P.p (hit n v).symm
    rw [he]
    exact h ((a*c) ^ n)
  let T : Module.End ℂ X.Space := (P.i.comp P.p) * Z
  have hp (n : ℕ) (x : X.Space) : (T ^ (n+1)) x = P.i ((M ^ n) (P.p (Z x))) := by
    induction n with
    | zero => rw [pow_one, pow_zero]; rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl
  obtain ⟨n,hn⟩ := hnil
  refine ⟨n+1, ?_⟩
  change T ^ (n+1) = 0
  ext x
  rw [hp, hn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end WordCompression

/-- Proportional traces for a family of finite-rank compressions fixing each
vector in turn force every simple subquotient of `X` to be equivalent to `S`. -/
theorem hasPrimaryCompositionFactors_of_compressedTrace (hS : S.IsIrreducible)
    (h : ∀ x : X.Space, ∃ (P : X.WordCompression) (Q : S.WordCompression) (c : ℂ),
      P.i (P.p x) = x ∧ ∀ a : Words, P.trace a = c * Q.trace a) :
    X.HasPrimaryCompositionFactors S := by
  apply hasPrimaryCompositionFactors_of_word_nilpotence hS
  intro x
  obtain ⟨P,Q,c,hx,htr⟩ := h x
  refine ⟨P.i.comp P.p, LinearMap.range Q.i, hx, P.mem, LinearMap.finiteDimensional_range _, ?_⟩
  intro a ha
  apply P.nilpotent_of_trace_mul_eq_zero a
  intro b
  have hz : (S.wordAction (b*a)).comp Q.i = 0 := by
    ext v
    rw [LinearMap.comp_apply, map_mul, Module.End.mul_apply, ha _ ⟨v,rfl⟩, map_zero, LinearMap.zero_apply]
  rw [htr, WordCompression.trace, compressedTrace, hz, LinearMap.comp_zero, map_zero, mul_zero]

end GKModule
end Langlands.RealReductive
