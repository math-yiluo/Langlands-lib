import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The quadratic Witt group

Fintzen–Kaletha, Appendix A.1, pp. 72–73. We present the group by nonsingular
spaces, imposing isometry, orthogonal addition and vanishing of the plane `xy`.
The class of a singular form uses its quotient by the radical.
-/

noncomputable section

namespace Langlands.Witt

universe u v

variable {k : Type u} [Field k]

/-- A finite-dimensional quadratic space with nonsingular polar pairing. -/
structure Space (k : Type u) [Field k] where
  V : Type u
  [add : AddCommGroup V]
  [module : Module k V]
  [finite : FiniteDimensional k V]
  q : QuadraticForm k V
  nonsingular : q.polarBilin.ker = ⊥

attribute [instance] Space.add Space.module Space.finite

/-- Orthogonal direct sum. -/
def Space.sum (P Q : Space k) : Space k where
  V := P.V × Q.V
  q := P.q.prod Q.q
  nonsingular := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    refine Prod.ext (LinearMap.ker_eq_bot'.mp P.nonsingular x.1 ?_)
      (LinearMap.ker_eq_bot'.mp Q.nonsingular x.2 ?_)
    · ext y
      simpa [QuadraticMap.polarBilin_apply_apply] using DFunLike.congr_fun hx (y, 0)
    · ext y
      simpa [QuadraticMap.polarBilin_apply_apply] using DFunLike.congr_fun hx (0, y)

/-- The hyperbolic plane with quadratic form `xy`. -/
def hyp (k : Type u) [Field k] : Space k where
  V := k × k
  q := QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)
  nonsingular := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Prod.ext
    · simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, mul_add]
        using DFunLike.congr_fun hx (0, 1)
    · simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, add_mul]
        using DFunLike.congr_fun hx (1, 0)

open FreeAbelianGroup (of)

/-- Relations of the Grothendieck presentation. -/
inductive Relation (k : Type u) [Field k] : FreeAbelianGroup (Space k) → Prop
  | iso (P Q : Space k) (e : P.q.Equivalent Q.q) : Relation k (of P - of Q)
  | sum (P Q : Space k) : Relation k (of (P.sum Q) - (of P + of Q))
  | hyp : Relation k (of (Witt.hyp k))

/-- The quadratic Witt group. -/
def QW (k : Type u) [Field k] :=
  FreeAbelianGroup (Space k) ⧸ AddSubgroup.closure {x | Relation k x}
  deriving AddCommGroup

namespace QW

/-- Projection onto the Witt group. -/
def projection (k : Type u) [Field k] : FreeAbelianGroup (Space k) →+ QW k :=
  QuotientAddGroup.mk' _

/-- The class of a nonsingular space. -/
def ofSpace (P : Space k) : QW k := projection k (of P)

theorem projection_relation {x : FreeAbelianGroup (Space k)} (h : Relation k x) :
    projection k x = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)

theorem ofSpace_eq {P Q : Space k} (e : P.q.Equivalent Q.q) : ofSpace P = ofSpace Q := by
  simpa only [ofSpace, map_sub, sub_eq_zero] using projection_relation (.iso P Q e)

@[simp] theorem ofSpace_sum (P Q : Space k) : ofSpace (P.sum Q) = ofSpace P + ofSpace Q := by
  simpa only [ofSpace, map_sub, map_add, sub_eq_zero] using projection_relation (.sum P Q)

@[simp] theorem ofSpace_hyp : ofSpace (hyp k) = 0 := projection_relation .hyp

/-- Descend an additive isometry invariant vanishing on the hyperbolic plane. -/
def lift {A : Type v} [AddCommGroup A] (f : Space k → A)
    (hi : ∀ P Q : Space k, P.q.Equivalent Q.q → f P = f Q)
    (hs : ∀ P Q : Space k, f (P.sum Q) = f P + f Q)
    (hh : f (hyp k) = 0) : QW k →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]
    intro x hx
    change Relation k x at hx
    change FreeAbelianGroup.lift f x = 0
    cases hx with
    | iso P Q e => simp [hi P Q e]
    | sum P Q => simp [hs]
    | hyp => simp [hh])

@[simp] theorem lift_ofSpace {A : Type v} [AddCommGroup A] (f : Space k → A)
    (hi hs hh) (P : Space k) : lift f hi hs hh (ofSpace P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

@[ext] theorem hom_ext {A : Type v} [AddCommGroup A] {f g : QW k →+ A}
    (h : ∀ P : Space k, f (ofSpace P) = g (ofSpace P)) : f = g := by
  have he : f.comp (projection k) = g.comp (projection k) := FreeAbelianGroup.lift_ext _ _ h
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.closure {x | Relation k x}) x
  exact DFunLike.congr_fun he y

end QW

variable [Invertible (2 : k)] {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The nonsingular quotient, with the quadratic form descended to the quotient. -/
def reduce (q : QuadraticForm k V) : Space k where
  V := V ⧸ q.radical
  q := q.lift q.radical le_rfl
  nonsingular := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
      ext w
      exact DFunLike.congr_fun hx (Submodule.Quotient.mk w)

/-- Witt class of a possibly singular quadratic form. -/
def classOf (q : QuadraticForm k V) : QW k := QW.ofSpace (reduce q)

/-- A surjective parametrization of a nonsingular space gives its Witt class. -/
theorem classOf_pullback (P : Space k) (f : V →ₗ[k] P.V) (hf : Function.Surjective f) :
    classOf (P.q.comp f) = QW.ofSpace P := by
  have hr : (P.q.comp f).radical = f.ker := by
    rw [QuadraticMap.radical_eq_ker_polarBilin, QuadraticMap.polarBilin_comp]
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      apply LinearMap.ker_eq_bot'.mp P.nonsingular
      ext w
      obtain ⟨u, rfl⟩ := hf w
      exact DFunLike.congr_fun h u
    · intro h
      ext w
      change P.q.polarBilin (f v) (f w) = 0
      rw [h, map_zero, LinearMap.zero_apply]
  apply QW.ofSpace_eq
  refine ⟨⟨(Submodule.quotEquivOfEq _ _ hr).trans (f.quotKerEquivOfSurjective hf), ?_⟩⟩
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ v => rfl

@[simp] theorem classOf_space (P : Space k) : classOf P.q = QW.ofSpace P :=
  classOf_pullback P LinearMap.id Function.surjective_id

variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Surjective pullback preserves the Witt class even for a singular target. -/
theorem classOf_comp (q : QuadraticForm k W) (f : V →ₗ[k] W) (hf : Function.Surjective f) :
    classOf (q.comp f) = classOf q :=
  classOf_pullback (reduce q) (q.radical.mkQ.comp f) (q.radical.mkQ_surjective.comp hf)

theorem classOf_equivalent {q : QuadraticForm k V} {r : QuadraticForm k W}
    (h : q.Equivalent r) : classOf q = classOf r := by
  obtain ⟨e⟩ := h
  have he : q = r.comp e.toLinearMap := by ext x; exact (e.map_app x).symm
  rw [he, classOf_comp r _ e.surjective]

@[simp] theorem classOf_prod (q : QuadraticForm k V) (r : QuadraticForm k W) :
    classOf (q.prod r) = classOf q + classOf r := by
  change _ = QW.ofSpace (reduce q) + QW.ofSpace (reduce r)
  rw [← QW.ofSpace_sum]
  let P := (reduce q).sum (reduce r)
  let f : V × W →ₗ[k] P.V := q.radical.mkQ.prodMap r.radical.mkQ
  have he : q.prod r = P.q.comp f := by
    ext x
    rfl
  rw [he]
  apply classOf_pullback P f
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := q.radical.mkQ_surjective x
  obtain ⟨w, rfl⟩ := r.radical.mkQ_surjective y
  exact ⟨(v, w), rfl⟩

@[simp] theorem classOf_zero : classOf (0 : QuadraticForm k V) = 0 := by
  have hs : Function.Surjective (LinearMap.fst k V V) := fun v => ⟨(v, 0), rfl⟩
  have h := classOf_comp (0 : QuadraticForm k V) _ hs
  have he : (0 : QuadraticForm k V).comp (LinearMap.fst k V V) =
      (0 : QuadraticForm k V).prod (0 : QuadraticForm k V) := by ext; simp
  rw [he, classOf_prod] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

end Langlands.Witt
