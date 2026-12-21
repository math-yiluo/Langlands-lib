import Langlands.Endoscopy.Classical.TitsEvenSpecialPullback

/-! # Weyl lifts of `SO_{2m+2}` inside `O_{2m+2}` and of its matrix model

Transport of Weyl lifts along a transport `t` of decompositions, and back along `t.symm`,
recovers the original lift. Transport is therefore a bijection of Weyl lifts. The Levi
isomorphism of a transported lift is the original one conjugated by the Levi isomorphisms of
the transports, so a Levi coordinate system in which the original lift acts coordinatewise
gives one for the transported lift, and periodicity of the Levi isomorphism is preserved.

For `special m d` and the matrix model `points m d`, the lift moved to the matrix model along
`specialTransport_symm s` is the unique matrix-model lift whose transport along
`specialTransport_full s` is the given lift. Its representative is the image of the given
representative under `specialEquiv F m d`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Lift

variable {D E : Parabolic G}

/-- Two Weyl lifts with the same representative are equal. -/
theorem ext_rep {w w' : Lift D E} (h : w.rep = w'.rep) : w = w' := by
  cases w
  cases w'
  cases h
  rfl

variable {e : H ≃ₜ* G} {D' E' : Parabolic H}

/-- Transport along `t` and `s`, then back along `t.symm` and `s.symm`, recovers the lift. -/
@[simp] theorem transport_transport_symm (w : Lift D E) (t : D'.Transport e D)
    (s : E'.Transport e E) : (w.transport t s).transport t.symm s.symm = w :=
  ext_rep (e.apply_symm_apply w.rep)

/-- Transport along `t.symm` and `s.symm`, then along `t` and `s`, recovers the lift. -/
@[simp] theorem transport_symm_transport (w : Lift D' E') (t : D'.Transport e D)
    (s : E'.Transport e E) : (w.transport t.symm s.symm).transport t s = w :=
  ext_rep (e.symm_apply_apply w.rep)

/-- Transport of Weyl lifts along `t` and `s` is a bijection. -/
def transportEquiv (t : D'.Transport e D) (s : E'.Transport e E) : Lift D E ≃ Lift D' E' where
  toFun w := w.transport t s
  invFun w := w.transport t.symm s.symm
  left_inv w := transport_transport_symm w t s
  right_inv w := transport_symm_transport w t s

@[simp] theorem transportEquiv_apply (t : D'.Transport e D) (s : E'.Transport e E)
    (w : Lift D E) : transportEquiv t s w = w.transport t s := rfl

@[simp] theorem transportEquiv_symm_apply (t : D'.Transport e D) (s : E'.Transport e E)
    (w : Lift D' E') : (transportEquiv t s).symm w = w.transport t.symm s.symm := rfl

/-- A lift on `G` transports to `w'` exactly when it is the transport of `w'` back along
`t.symm` and `s.symm`. -/
theorem transport_eq_iff (w : Lift D E) (w' : Lift D' E') (t : D'.Transport e D)
    (s : E'.Transport e E) : w.transport t s = w' ↔ w = w'.transport t.symm s.symm :=
  (transportEquiv t s).eq_symm_apply.symm

variable [NonarchimedeanGroup G] [NonarchimedeanGroup H]

/-- The Levi isomorphism of the transported lift is `s.leviEquiv⁻¹ ∘ w.levi ∘ t.leviEquiv`. -/
theorem levi_transport (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E) :
    (w.transport t s).levi = (t.leviEquiv.trans w.levi).trans s.leviEquiv.symm :=
  ContinuousMulEquiv.ext fun x => s.leviEquiv.injective (by
    rw [transport_levi, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.trans_apply])

/-- Iterates of the Levi isomorphism of the transported lift correspond to iterates of the
original one. -/
theorem levi_transport_iterate (w : Lift D D) (t : D'.Transport e D) (z : ℕ) (x : D'.M) :
    t.leviEquiv ((⇑(w.transport t t).levi)^[z] x) = (⇑w.levi)^[z] (t.leviEquiv x) := by
  induction z generalizing x with
  | zero => rfl
  | succ z ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, transport_levi]

/-- The Levi isomorphism of the transported lift has period `z` exactly when that of the
original lift does. -/
theorem levi_transport_periodic_iff (w : Lift D D) (t : D'.Transport e D) (z : ℕ) :
    (∀ x, (⇑(w.transport t t).levi)^[z] x = x) ↔ ∀ x, (⇑w.levi)^[z] x = x := by
  constructor
  · intro h x
    have hx := levi_transport_iterate w t z (t.leviEquiv.symm x)
    rw [h, ContinuousMulEquiv.apply_symm_apply] at hx
    exact hx.symm
  · intro h x
    apply t.leviEquiv.injective
    rw [levi_transport_iterate, h]

/-- If `w.levi` acts coordinatewise by `θ` in the Levi coordinates `α`, then the transported
lift acts coordinatewise by `θ` in the coordinates `t.leviEquiv.trans α`. -/
theorem coordinates_transport {ι : Type*} {Q : ι → Type*} [∀ i, Group (Q i)]
    [∀ i, TopologicalSpace (Q i)] (w : Lift D D) (t : D'.Transport e D)
    (α : D.M ≃ₜ* (∀ i, Q i)) (θ : ∀ i, Q i ≃* Q i)
    (h : ∀ x i, α (w.levi x) i = θ i (α x i)) (x : D'.M) (i : ι) :
    (t.leviEquiv.trans α) ((w.transport t t).levi x) i =
      θ i ((t.leviEquiv.trans α) x i) := by
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, transport_levi]
  exact h _ i

end Lift

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints PadicFull

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- Transport along `specialTransport_full s` is a bijection from the Weyl lifts of the
matrix-model standard parabolic attached to `stableFlag s` to those of
`specialParabolic fullParabolicStatement s`; its inverse is transport along
`specialTransport_symm s`. -/
def specialLiftEquiv (s : StandardFlag m d) :
    Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s)) ≃
      Lift (specialParabolic fullParabolicStatement s)
        (specialParabolic fullParabolicStatement s) :=
  Lift.transportEquiv (specialTransport_full s) (specialTransport_full s)

@[simp] theorem specialLiftEquiv_apply (s : StandardFlag m d)
    (w : Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s))) :
    specialLiftEquiv s w = w.transport (specialTransport_full s) (specialTransport_full s) :=
  rfl

@[simp] theorem specialLiftEquiv_symm_apply (s : StandardFlag m d)
    (u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)) :
    (specialLiftEquiv s).symm u =
      u.transport (specialTransport_symm s) (specialTransport_symm s) :=
  rfl

/-- The representative of a lift moved to the matrix model is the image under
`specialEquiv F m d` of the given representative. -/
@[simp] theorem transport_symm_rep (s : StandardFlag m d)
    (u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)) :
    (u.transport (specialTransport_symm s) (specialTransport_symm s)).rep =
      specialEquiv F m d u.rep :=
  rfl

/-- A matrix-model lift moved to `special m d` and back is the original lift. -/
@[simp] theorem transport_full_transport_symm (s : StandardFlag m d)
    (w : Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s))) :
    (w.transport (specialTransport_full s) (specialTransport_full s)).transport
      (specialTransport_symm s) (specialTransport_symm s) = w :=
  (specialLiftEquiv s).symm_apply_apply w

/-- A lift on `special m d` moved to the matrix model and back is the original lift. -/
@[simp] theorem transport_symm_transport_full (s : StandardFlag m d)
    (u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)) :
    (u.transport (specialTransport_symm s) (specialTransport_symm s)).transport
      (specialTransport_full s) (specialTransport_full s) = u :=
  (specialLiftEquiv s).apply_symm_apply u

/-- The lift on the matrix model obtained from `u` along `specialTransport_symm s` is the
unique matrix-model lift whose transport along `specialTransport_full s` is `u`. -/
theorem transport_symm_eq_iff (s : StandardFlag m d)
    (u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s))
    (w : Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s))) :
    u.transport (specialTransport_symm s) (specialTransport_symm s) = w ↔
      w.transport (specialTransport_full s) (specialTransport_full s) = u :=
  (specialLiftEquiv s).symm_apply_eq.trans eq_comm

end Langlands.Endoscopy.ClassicalTits.Even
