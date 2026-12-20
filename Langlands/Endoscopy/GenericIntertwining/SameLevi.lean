import Langlands.Endoscopy.GenericIntertwining.LeftNormalized
import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Cohomology.Continuous.InnerConjugation
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport
import Langlands.Representation.Aubert.General.ConjugateParabolic

/-! # Same-Levi intertwining integrals and their transport by a Weyl lift

The unnormalized operator `J_{Q'|Q}(π)` between two parabolics with the same
Levi factor, given by its integral over `(N_Q ∩ N_{Q'}) \ N_{Q'}`, and the
homeomorphism of integration domains by which a Weyl lift `x̃` with
`Q = x̃⁻¹ E x̃` identifies `(N_D ∩ N_Q) \ N_Q` with the domain
`(x̃ N_D x̃⁻¹ ∩ N_E) \ N_E` of the Weyl integral of `x`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The unnormalized same-Levi integral
`J_{Q'|Q}(π) f (g) = ∫_{(N_Q ∩ N_{Q'}) \ N_{Q'}} f (u g) du`, required on all
sections and at every point (the Weyl integral with representative `1`). -/
def LeviParabolic.Realizes {M : Subgroup G} (Q Q' : LeviParabolic M)
    (π : Representation ℂ M V) [MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    (μ : Measure (WeylQuotient Q.N Q'.N 1))
    (J : (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)) : Prop :=
  ∀ (f : Q.toParabolic.sections π) (g : G),
    HasWeylIntegral π Q.N Q'.N 1 μ (Q.toParabolic.eval π f) g (Q'.toParabolic.eval π (J f) g)

variable {D E F : Parabolic G} {x : Lift D E} {Q : LeviParabolic D.M}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- `y ∈ D.M` iff `x̃ y x̃⁻¹ ∈ E.M`, in the form used for conjugation by `x̃⁻¹`. -/
theorem Lift.levi_iff (x : Lift D E) (y : G) : y ∈ D.M ↔ x.rep⁻¹⁻¹ * y * x.rep⁻¹ ∈ E.M := by
  rw [inv_inv]
  exact x.carries y

/-- The parabolic `x̃⁻¹ E x̃`, a parabolic decomposition with Levi factor `D.M`. -/
def Lift.pullback (x : Lift D E) : LeviParabolic D.M where
  P := conjugateSubgroup x.rep⁻¹ E.P
  N := conjugateSubgroup x.rep⁻¹ E.N
  split := E.split.conjugateWithLevi x.rep⁻¹ x.levi_iff
  closed := isClosed_conjugateSubgroup x.rep⁻¹ E.closed

omit [LocallyCompactSpace G] in
/-- `x̃` carries `x̃⁻¹ E x̃` onto `E`. -/
theorem Lift.transports_pullback (x : Lift D E) : x.Transports x.pullback E.toLevi where
  parabolic g := by
    change g ∈ conjugateSubgroup x.rep⁻¹ E.P ↔ _
    rw [mem_conjugateSubgroup, inv_inv]
  radical g := by
    change g ∈ conjugateSubgroup x.rep⁻¹ E.N ↔ _
    rw [mem_conjugateSubgroup, inv_inv]

omit [LocallyCompactSpace G] in
/-- For `w̃ = b̃ ã z` with `z` central in `D.M`, `ã` carries `(w̃)⁻¹ F w̃` onto
`b̃⁻¹ F b̃`. -/
theorem LiftProduct.transports_pullback {a : Lift D E} {b : Lift E F} {w : Lift D F}
    (p : LiftProduct a b w) : a.Transports w.pullback b.pullback := by
  have hc : b.rep * a.rep * (p.z : G) * (b.rep * a.rep)⁻¹ ∈ F.P := by
    have hz : ((p.z : D.M) : G) ∈ w.pullback.P := w.pullback.split.levi_le p.z.property
    change _ ∈ conjugateSubgroup w.rep⁻¹ F.P at hz
    rw [mem_conjugateSubgroup, inv_inv, p.rep] at hz
    have he : b.rep * a.rep * (p.z : G) * (p.z : G) * (b.rep * a.rep * (p.z : G))⁻¹ =
        b.rep * a.rep * (p.z : G) * (b.rep * a.rep)⁻¹ := by group
    rwa [he] at hz
  have step : ∀ H : Subgroup G,
      b.rep * a.rep * (p.z : G) * (b.rep * a.rep)⁻¹ ∈ Subgroup.normalizer (H : Set G) →
      ∀ g : G, w.rep * g * w.rep⁻¹ ∈ H ↔ b.rep * (a.rep * g * a.rep⁻¹) * b.rep⁻¹ ∈ H := by
    intro H hn g
    rw [Subgroup.mem_normalizer_iff] at hn
    rw [hn (b.rep * (a.rep * g * a.rep⁻¹) * b.rep⁻¹), p.rep]
    have he : b.rep * a.rep * (p.z : G) * g * (b.rep * a.rep * (p.z : G))⁻¹ =
        b.rep * a.rep * (p.z : G) * (b.rep * a.rep)⁻¹ * (b.rep * (a.rep * g * a.rep⁻¹) * b.rep⁻¹) *
          (b.rep * a.rep * (p.z : G) * (b.rep * a.rep)⁻¹)⁻¹ := by group
    rw [he]
  constructor
  · intro g
    change g ∈ conjugateSubgroup w.rep⁻¹ F.P ↔ a.rep * g * a.rep⁻¹ ∈ conjugateSubgroup b.rep⁻¹ F.P
    rw [mem_conjugateSubgroup, mem_conjugateSubgroup, inv_inv, inv_inv]
    exact step F.P (Subgroup.le_normalizer hc) g
  · intro g
    change g ∈ conjugateSubgroup w.rep⁻¹ F.N ↔ a.rep * g * a.rep⁻¹ ∈ conjugateSubgroup b.rep⁻¹ F.N
    rw [mem_conjugateSubgroup, mem_conjugateSubgroup, inv_inv, inv_inv]
    exact step F.N (F.split.le_normalizer hc) g


omit [LocallyCompactSpace G] in
/-- The source intersections correspond: `u ∈ N_D` iff `x̃ u x̃⁻¹ ∈ x̃ N_D x̃⁻¹`. -/
theorem Lift.Transports.moved_iff (u : G) :
    u ∈ movedRadical D.N 1 ↔ Continuous.innerConjugationEquiv x.rep u ∈ movedRadical D.N x.rep := by
  simp only [movedRadical, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Continuous.innerConjugationEquiv_apply, inv_one, one_mul, mul_one, inv_inv]
  constructor <;> intro hu
  · convert hu using 1
    group
  · convert hu using 1
    group

/-- The conjugation `u ↦ x̃ u x̃⁻¹` from `(N_D ∩ N_Q) \ N_Q` onto the domain
`(x̃ N_D x̃⁻¹ ∩ N_E) \ N_E` of the Weyl integral of `x`, for `Q = x̃⁻¹ E x̃`. -/
def Lift.Transports.quotient (h : x.Transports Q E.toLevi) :
    WeylQuotient D.N Q.N 1 ≃ₜ x.domain :=
  Plancherel.StandardIntertwining.ambientEquivQuotient
    (Continuous.innerConjugationEquiv x.rep) Lift.Transports.moved_iff h.radical

omit [LocallyCompactSpace G] in
theorem Lift.Transports.quotient_mk (h : x.Transports Q E.toLevi) (u : Q.N) :
    h.quotient (Quotient.mk _ u) =
      Quotient.mk _ (⟨x.rep * u * x.rep⁻¹, (h.radical u).mp u.property⟩ : E.N) :=
  rfl

end Langlands.Endoscopy.GenericIntertwining
