import Langlands.Endoscopy.GenericIntertwining.LeviIntegral
import Langlands.Endoscopy.GenericIntertwining.Translation

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining.Lift.Transports
open Aubert.General HarmonicAnalysis.SmoothWeakIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G} {u : Lift D F}
    {Q : LeviParabolic D.M} (h : u.Transports Q F.toLevi)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ D.M V}

/-- A Weyl integral returned to a specified common-Levi model. -/
def entry (J : (D.ind π).IntertwiningMap (F.ind (u.act π))) :
    (D.ind π).IntertwiningMap (Q.toParabolic.ind π) :=
  (h.conjugator.left π).symm.toIntertwiningMap.comp J

theorem entry_eval (J : (D.ind π).IntertwiningMap (F.ind (u.act π)))
    (f : D.sections π) (g : G) :
    Q.toParabolic.eval π (h.entry J f) g = F.eval (u.act π) (J f) (u.rep * g) :=
  h.conjugator_left_symm_eval π (J f) g

variable [MeasurableSpace (WeylQuotient D.N Q.N 1)] [BorelSpace (WeylQuotient D.N Q.N 1)]
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ξ : Measure (WeylQuotient D.N Q.N 1)} (s : X → Q.N)

/-- A common coordinate measure can be projected onto each of the two
quotients, without imposing any specific presentation of the target radical. -/
theorem realizes_entry [MeasurableSpace u.domain] [BorelSpace u.domain] {μ : Measure u.domain}
    (hs : MeasurePreserving (fun x => Quotient.mk _ (s x)) ν ξ)
    (ht : MeasurePreserving (fun x => h.quotient (Quotient.mk _ (s x))) ν μ)
    {J : (D.ind π).IntertwiningMap (F.ind (u.act π))} (hj : u.Realizes π μ J) :
    D.toLevi.Realizes Q π ξ (h.entry J) := by
  have he : Q = u.pullback := by
    have hp : Q.P = u.pullback.P := Subgroup.ext fun g =>
      (h.parabolic g).trans (u.transports_pullback.parabolic g).symm
    have hn : Q.N = u.pullback.N := Subgroup.ext fun g =>
      (h.radical g).trans (u.transports_pullback.radical g).symm
    cases Q
    generalize u.pullback = R at hp hn ⊢
    cases R
    congr
  subst Q
  apply u.realizes_toLeviIntegral J _ hj
  refine ⟨h.quotient.measurable, ?_⟩
  rw [← hs.map_eq, Measure.map_map h.quotient.measurable hs.measurable]
  exact ht.map_eq

variable (c : Conjugator D E) {w : Lift E F}

/-- Keep the literal product lift, including any nontrivial element of
the Levi left by multiplication of two signed representatives. -/
def exactProduct (hu : u.rep = w.rep * c.rep) : LiftProduct c.toLift w u :=
  ⟨1, (Subgroup.center D.M).one_mem, by simpa using hu⟩

/-- First translate the input, then perform the Weyl integral and finally
undo the full product on the output. -/
def returnEntry (hu : u.rep = w.rep * c.rep) (π : Representation ℂ D.M V)
    (J : (E.ind (c.toLift.act π)).IntertwiningMap (F.ind (w.act (c.toLift.act π)))) :
    (D.ind π).IntertwiningMap (Q.toParabolic.ind π) :=
  h.entry ((F.map ((exactProduct c hu).align π)).comp (J.comp (c.left π).toIntertwiningMap))

omit [MeasurableSpace (WeylQuotient D.N Q.N 1)] [BorelSpace (WeylQuotient D.N Q.N 1)] in
theorem returnEntry_eval (hu : u.rep = w.rep * c.rep) (π : Representation ℂ D.M V)
    (J : (E.ind (c.toLift.act π)).IntertwiningMap (F.ind (w.act (c.toLift.act π))))
    (f : D.sections π) (g : G) :
    Q.toParabolic.eval π (h.returnEntry c hu π J f) g =
      F.eval _ (J (c.left π f)) (u.rep * g) := by
  rw [returnEntry, entry_eval]
  exact (exactProduct c hu).map_align_eval π rfl _ _

theorem realizes_returnEntry (hu : u.rep = w.rep * c.rep)
    [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}
    (hs : MeasurePreserving (fun x => Quotient.mk _ (s x)) ν ξ)
    (ht : MeasurePreserving (fun x => (Quotient.mk _
      (⟨u.rep * (s x : G) * u.rep⁻¹, (h.radical _).mp (s x).2⟩ : F.N) : w.domain)) ν μ)
    {J : (E.ind (c.toLift.act π)).IntertwiningMap (F.ind (w.act (c.toLift.act π)))}
    (hj : w.Realizes (c.toLift.act π) μ J) :
    D.toLevi.Realizes Q π ξ (h.returnEntry c hu π J) := by
  have he : w = c.residual u := by
    have hr : w.rep = (c.residual u).rep := by
      change w.rep = u.rep * c.rep⁻¹
      rw [hu, mul_inv_cancel_right]
    cases w
    generalize c.residual u = r at hr ⊢
    cases r
    congr
  subst w
  let : MeasurableSpace u.domain := borel _
  have : BorelSpace u.domain := ⟨rfl⟩
  apply h.realizes_entry s hs _ (c.realizes_translate u π hj)
  have hp : MeasurePreserving (c.quotient u) μ (μ.map (c.quotient u)) :=
    ⟨(c.quotient u).measurable, rfl⟩
  convert hp.comp ht using 1
  funext x
  rw [Function.comp_apply, Conjugator.quotient_mk, quotient_mk]

end Langlands.Endoscopy.GenericIntertwining.Lift.Transports
