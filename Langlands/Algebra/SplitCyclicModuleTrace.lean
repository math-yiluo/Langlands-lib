import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.Basic

/-! # The trace of the idempotent of a split cyclic module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.SplitCyclicModule

variable {k A P N : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup P] [Module A P]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Evaluate a module homomorphism at a vector of the source. -/
def evaluate (u : P) : (P →ₗ[A] N) →ₗ[k] N where
  toFun f := f u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def moduleHomFromVector (s : P →ₗ[A] A) (y : N) : P →ₗ[A] N where
  toFun x := s x • y
  map_add' x z := by rw [map_add, add_smul]
  map_smul' a x := by
    rw [map_smul, RingHom.id_apply]
    exact mul_smul a (s x) y

/-- An `A`-linear section into the regular module sends a target vector `y` to the
homomorphism `x ↦ s(x) • y`. -/
def homFromVector (s : P →ₗ[A] A) : N →ₗ[k] (P →ₗ[A] N) where
  toFun := moduleHomFromVector s
  map_add' y z := by ext x; exact smul_add (s x) y z
  map_smul' r y := by ext x; exact smul_comm (s x) r y

/-- Postcomposition with an `A`-linear endomorphism, viewed over the coefficient field. -/
def postcompose (γ : N →ₗ[A] N) : (P →ₗ[A] N) →ₗ[k] (P →ₗ[A] N) where
  toFun f := γ.comp f
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' r f := LinearMap.ext fun x => LinearMap.map_smul_of_tower γ r (f x)

/-- An `A`-linear section of a cyclic map of a simple module over a semisimple ring. -/
theorem exists_section_of_simple [IsSemisimpleRing A] [IsSimpleModule A P]
    (u : P) (hu : u ≠ 0) : ∃ s : P →ₗ[A] A, ∀ x, s x • u = x := by
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (LinearMap.toSpanSingleton A P u)
    (IsSimpleModule.toSpanSingleton_surjective A hu) LinearMap.id
  exact ⟨s, LinearMap.congr_fun hs⟩

theorem isIdempotentElem_section_apply (u : P) (s : P →ₗ[A] A) (hs : ∀ x, s x • u = x) :
    IsIdempotentElem (s u) := by
  change s u • s u = s u
  rw [← map_smul, hs]

variable (k N) in
/-- A section of the cyclic map at `u` gives the trace of the projected operator on a
finite-dimensional target as the postcomposition trace on its multiplicity space. -/
def SplitCyclicModuleTraceStatement (u : P) (s : P →ₗ[A] A) : Prop :=
  (∀ x, s x • u = x) → Module.Finite k N →
    Module.Finite k (P →ₗ[A] N) ∧ ∀ γ : N →ₗ[A] N,
      LinearMap.trace k N (Algebra.lsmul k k N (s u) ∘ₗ γ.restrictScalars k) =
        LinearMap.trace k (P →ₗ[A] N) (postcompose γ)

/-- Factor the projected operator through the multiplicity space and commute the two factors
in the trace. -/
theorem splitCyclicModuleTrace (u : P) (s : P →ₗ[A] A) :
    SplitCyclicModuleTraceStatement k N u s := by
  intro hs hN
  let E : (P →ₗ[A] N) →ₗ[k] N := evaluate u
  let L : N →ₗ[k] (P →ₗ[A] N) := homFromVector s
  have hLE : Function.LeftInverse L E := by
    intro f
    ext x
    change s x • f u = f x
    rw [← map_smul, hs]
  have hfin : Module.Finite k (P →ₗ[A] N) := Module.Finite.of_injective E hLE.injective
  refine ⟨hfin, fun γ => ?_⟩
  have hproj : E ∘ₗ L = Algebra.lsmul k k N (s u) := rfl
  have hpost : L ∘ₗ (γ.restrictScalars k ∘ₗ E) = (postcompose γ : (P →ₗ[A] N) →ₗ[k] _) := by
    ext f x
    change s x • γ (f u) = γ (f x)
    rw [← map_smul, ← map_smul, hs]
  rw [← hproj, LinearMap.comp_assoc, LinearMap.trace_comp_comm' (L ∘ₗ γ.restrictScalars k) E,
    LinearMap.comp_assoc, hpost]

/-- On the split cyclic module itself the trace of the idempotent equals the dimension
of its module endomorphism space. -/
theorem trace_section_apply_eq_finrank_end [Module k P] [IsScalarTower k A P] [Module.Finite k P]
    (u : P) (s : P →ₗ[A] A) (hs : ∀ x, s x • u = x) :
    LinearMap.trace k P (Algebra.lsmul k k P (s u)) = (Module.finrank k (Module.End A P) : k) := by
  obtain ⟨hfin, h⟩ := splitCyclicModuleTrace (k := k) (N := P) u s hs inferInstance
  have hr := h LinearMap.id
  have hpost : (postcompose (LinearMap.id : Module.End A P) : Module.End k (Module.End A P)) =
      LinearMap.id := by
    ext f x
    rfl
  have hid : (LinearMap.id : Module.End A P).restrictScalars k = LinearMap.id := rfl
  rw [hpost, hid, LinearMap.comp_id, LinearMap.trace_id] at hr
  exact hr

/-- The idempotent kills a simple module which is inequivalent to the split cyclic module. -/
theorem section_apply_smul_eq_zero [IsSimpleModule A P] [IsSimpleModule A N]
    (u : P) (s : P →ₗ[A] A) (h : IsEmpty (P ≃ₗ[A] N)) (y : N) : s u • y = 0 := by
  by_contra hy
  let f := moduleHomFromVector s y
  have hf : f ≠ 0 := fun hzero => hy (LinearMap.congr_fun hzero u)
  exact h.false (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf))

end Langlands.Algebra.SplitCyclicModule
