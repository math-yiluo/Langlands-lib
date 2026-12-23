import Langlands.Endoscopy.CoTempered.IntegralSeries
import Langlands.Endoscopy.CoTempered.ReorderCoefficients
import Langlands.Endoscopy.CoTempered.SortedCharts

/-! # Comparing the two continued reordering operators with marked integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory Mixed

universe g r v t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G} {w : Lift D E}

namespace StandardIntegral
variable {π : SmoothRep.{0,g,v} ℂ D.M} {σ : SmoothRep.{0,g,r} ℂ D.M}

/-- Transport both inducing representations by the same lift. -/
def along (w : Lift D E) (e : σ.representation.Equiv π.representation) :
    (w.act σ.representation).Equiv (w.act π.representation) :=
  Representation.Equiv.mk e.toLinearEquiv (fun m => e.isIntertwining' (w.levi.symm m))

/-- The two integrals may use different realizations of the inducing space. -/
theorem natural [MeasurableSpace w.domain] [BorelSpace w.domain]
    (J : StandardIntegral w π) (I : StandardIntegral w σ) (h : I.measure = J.measure)
    (closed : IsClosed (D.M : Set G)) (e : σ.representation.Equiv π.representation)
    (f : D.sections σ.representation) :
    E.map (along (σ := σ) (π := π) w e) (I.weyl f) = J.weyl (D.map e f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hI := I.realizes
  rw [h] at hI
  obtain ⟨F,hF,hi⟩ := hI f x
  have hmap := hi.map e.toIntertwiningMap
  refine hmap.unique (Plancherel.StandardIntertwining.compactCofinal closed) π.isSmooth ?_
  refine (hasWeylIntegral_iff_of_formula (fun q => e (F q)) ?_).mp (J.realizes (D.map e f) x)
  intro n
  rw [hF, Parabolic.map_eval]

end StandardIntegral

namespace Series.IntegralData
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}
  {π : SmoothRep.{0,g,r} ℂ D.M}
  (I : A.IntegralData B) (e : Fin k → ℝ)

/-- Target coordinates are determined by the identification on the source
and the underlying lift. -/
def target (hD : A.D = D) (hE : B.D = E) (hr : I.change.w.rep = w.rep)
    (L : ((A.onLine e).atParabolic hD).representation.Equiv π.representation) :
    ((B.onLine e).induced 0).act.Equiv (E.ind (w.act π.representation)) := by
  subst D E
  have hw : w = I.change.w := by cases w; congr 1; exact hr.symm
  subst w
  let p := exponents b e 0
  let a := StandardIntegral.along (σ := A.twisted p) (π := π) I.change.w L
  exact Aubert.General.normalizedInductionEquivOfEquiv B.D.split B.D.closed
    (A := B.twisted p) (B := SmoothRep.of (I.change.w.act π.representation)
      (isSmooth_comp _ I.change.w.levi.symm.continuous π.isSmooth))
    ((I.change.identify p).symm.trans a)

theorem target_integral [m : MeasurableSpace w.domain] [bm : BorelSpace w.domain]
    [m' : MeasurableSpace I.change.w.domain] [bm' : BorelSpace I.change.w.domain]
    (hD : A.D = D) (hE : B.D = E) (hr : I.change.w.rep = w.rep)
    (L : ((A.onLine e).atParabolic hD).representation.Equiv π.representation)
    (h : A.χ (exponents b e 0) ∈ I.Ω) (J : StandardIntegral w π)
    (vol : HEq (I.J ⟨A.χ (exponents b e 0),h⟩).measure J.measure)
    (closed : IsClosed (D.M : Set G)) (f : ((A.onLine e).induced 0).Sec) :
    I.target e (w := w) (π := π) hD hE hr L (I.arrow (exponents b e 0) f) =
      I.scalar ⟨A.χ (exponents b e 0),h⟩ •
        J.weyl ((A.onLine e).atParabolicEquiv hD (π := π) L f) := by
  subst D E
  have hw : w = I.change.w := by cases w; congr 1; exact hr.symm
  subst w
  have hm : m' = m := bm'.measurable_eq.trans bm.measurable_eq.symm
  subst m'
  let p := exponents b e 0
  let T := I.target e (w := I.change.w) (π := π) rfl rfl rfl L
  let R := I.J ⟨A.χ p,h⟩
  let c := I.scalar ⟨A.χ p,h⟩
  let a := StandardIntegral.along (σ := A.twisted p) (π := π) I.change.w L
  have cancel (y : B.D.sections (I.change.w.act (A.twisted p).representation)) :
      T (B.D.map (I.change.identify p) y) = B.D.map a y := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact congrArg a ((I.change.identify p).toLinearEquiv.symm_apply_apply (y.1.1 x))
  calc
    _ = T (c • B.D.map (I.change.identify p) (R.weyl f)) :=
      congrArg T (I.integral p h f)
    _ = c • T (B.D.map (I.change.identify p) (R.weyl f)) := map_smul T c _
    _ = c • B.D.map a (R.weyl f) := congrArg (c • ·) (cancel _)
    _ = _ := congrArg (c • ·) (J.natural R (eq_of_heq vol) closed L f)

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The mark belongs to the convergence region. Identify the parabolics,
representative, measure and scalar with those of a prescribed integral. -/
structure Mark (J : StandardIntegral w π) (c : ℂ) where
  same : A.D = D
  same' : B.D = E
  rep : I.change.w.rep = w.rep
  levi : ((A.onLine e).atParabolic same).representation.Equiv π.representation
  mem : A.χ (exponents b e 0) ∈ I.Ω
  [meas : MeasurableSpace I.change.w.domain]
  [borel : BorelSpace I.change.w.domain]
  vol : HEq (I.J ⟨A.χ (exponents b e 0),mem⟩).measure J.measure
  scalar : I.scalar ⟨A.χ (exponents b e 0),mem⟩ = c

namespace Mark
variable {I e} {J : StandardIntegral w π} {c : ℂ} (M : I.Mark e J c)

def source : ((A.onLine e).induced 0).act.Equiv (D.ind π.representation) :=
  (A.onLine e).atParabolicEquiv M.same (π := π) M.levi

def dest : ((B.onLine e).induced 0).act.Equiv (E.ind (w.act π.representation)) :=
  I.target e (w := w) (π := π) M.same M.same' M.rep M.levi

theorem arrow_eq (closed : IsClosed (D.M : Set G)) (f : ((A.onLine e).induced 0).Sec) :
    M.dest (I.arrow (exponents b e 0) f) = c • J.weyl (M.source f) := by
  let := M.meas
  let := M.borel
  exact (I.target_integral e M.same M.same' M.rep M.levi M.mem J M.vol closed f).trans
    (congrArg (fun z : ℂ => z • J.weyl (M.source f)) M.scalar)

end Mark
end Series.IntegralData

namespace Mixed.IntegralDiagram
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {π : SmoothRep.{0,g,r} ℂ D.M} [MeasurableSpace w.domain] [BorelSpace w.domain]
  (Y : IntegralDiagram.{g,r} b k K) {e : Fin k → ℝ} (H : Y.upper.Images e)
  (a : (H.diagram.compact.fiber 0).Identification) (J : MatchedReorder w π)
  (L : Y.reorder.Mark e J.left J.scalar)
  (R : Y.reorder'.Mark e J.right J.scalar)

/-- Only the two inducing extension tests remain after matching the
representatives, measures and scalars of the initial integrals. -/
def tests (closed : IsClosed (D.M : Set G))
    (two : ∀ f, D.eval _ (L.source (a.atTwo f)) 1 = J.Φ (D.eval _ (R.source f) 1))
    (one : ∀ f, E.eval _ (L.dest (a.atOne f)) 1 = J.Φ (E.eval _ (R.dest f) 1)) :
    J.Tests a L.source := by
  refine J.ofCoefficients a L.source closed R.source L.dest R.dest ?_ ?_ two one
  · intro f
    exact (J.left.value_iff closed J.scalar (L.source f) _).mp
      (congrArg (fun v => E.eval (w.act π.representation) v 1) (L.arrow_eq closed f))
  · intro f
    rw [← J.same]
    exact (J.right.value_iff closed J.scalar (R.source f) _).mp
      (congrArg (fun v => E.eval (w.act J.τ) v 1) (R.arrow_eq closed f))

end Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram
