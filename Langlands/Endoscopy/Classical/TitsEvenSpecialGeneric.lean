import Langlands.Endoscopy.Classical.TitsEvenSpecialTransport
import Langlands.Endoscopy.Tempered.FixesGenericTransport

/-! # Generic summands of induced representations of `SO_{2m+2}` inside `O_{2m+2}`

Self-maps of representations induced from a standard parabolic subgroup of the matrix model
`points m d` of `SO_{2m+2}` correspond, under the isomorphism `specialInd`, to the self-maps of
representations induced from `specialParabolic fullParabolicStatement s` of the identity
component `special m d` of `O_{2m+2}`, formed with the transported Weyl lift, operator and
extension. If a self-map on the matrix model fixes the generic summands of the transferred
splittings, its transport fixes the generic summands on `special m d` for the pulled back
character. -/

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints PadicFull

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- Every Weyl lift of `specialParabolic fullParabolicStatement s` to itself is the transport
of the lift of the standard parabolic of the matrix model with representative
`specialEquiv F m d w'.rep`. -/
theorem exists_transport_eq (s : StandardFlag m d)
    (w' : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)) :
    ∃ w : Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s)),
      w.transport (specialTransport_full s) (specialTransport_full s) = w' := by
  obtain ⟨r, hr⟩ := w'
  refine ⟨⟨specialEquiv F m d r, fun g => ?_⟩, ?_⟩
  · have h1 := (specialTransport_full (F := F) s).levi ((specialEquiv F m d).symm g)
    have h2 := (specialTransport_full (F := F) s).levi (r * (specialEquiv F m d).symm g * r⁻¹)
    rw [(specialEquiv F m d).apply_symm_apply] at h1
    simp only [map_mul, map_inv, (specialEquiv F m d).apply_symm_apply] at h2
    rw [← h1, ← h2]
    exact hr _
  · simp only [Lift.transport, (specialEquiv F m d).symm_apply_apply]

/-- Let `w`, `R a` and `A a` be a Weyl lift, intertwining operators and extensions for the
standard parabolic of the matrix model attached to `stableFlag s`, and let `Δ a` be splittings
of the representations induced from `specialParabolic fullParabolicStatement s` of the
transported inducing representations. If the self-maps `w.selfMap (π a) (R a) (A a)` fix every
`(U, χ)`-generic summand of the splittings transferred along `specialInd`, then the transported
self-maps fix every generic summand of `Δ a` for `U.comap (specialEquiv F m d)` and the pulled
back character. -/
theorem specialFixesGeneric (s : StandardFlag m d)
    (w : Lift (standardParabolic F (stableFlag s)) (standardParabolic F (stableFlag s)))
    {J : Type*} {X : J → Type*} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (π : ∀ a, Representation ℂ (standardParabolic F (stableFlag s)).M (X a))
    (R : ∀ a, ((standardParabolic F (stableFlag s)).ind (π a)).IntertwiningMap
      ((standardParabolic F (stableFlag s)).ind (w.act (π a))))
    (A : ∀ a, (w.act (π a)).Equiv (π a))
    (U : Subgroup (points m d)) (χ : U →* ℂˣ)
    (Δ : ∀ a, Tempered.Splitting ((specialParabolic fullParabolicStatement s).ind
      ((π a).comp (specialTransport_full s).leviEquiv.toMonoidHom)))
    (h : Tempered.FixesGeneric (fun a => w.selfMap (π a) (R a) (A a))
      (fun a => (Δ a).transfer (specialEquiv F m d) (specialInd s (π a))) U χ) :
    Tempered.FixesGeneric
      (fun a => (w.transport (specialTransport_full s) (specialTransport_full s)).selfMap
        ((π a).comp (specialTransport_full s).leviEquiv.toMonoidHom)
        (w.transportOperator (specialTransport_full s) (specialTransport_full s) (π a) (R a))
        (w.transportExtension (specialTransport_full s) (π a) (A a)))
      Δ (U.comap (specialEquiv F m d).toMonoidHom)
      (Tempered.comapCharacter (specialEquiv F m d).toMonoidHom U χ) :=
  Tempered.fixesGeneric_of_transfer (specialEquiv F m d) (fun a => specialInd s (π a)) _ _
    (fun a f => (w.selfMap_transport (specialTransport_full s) (π a) (R a) (A a) f).symm)
    Δ U χ h

end Langlands.Endoscopy.ClassicalTits.Even
