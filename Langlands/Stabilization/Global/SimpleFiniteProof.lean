import Langlands.Stabilization.Global.SimpleFinite

/-! # Lifting fixed auxiliary tests through a simple finite coordinate -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global

theorem simpleFinite : SimpleFiniteStatement := by
  intro hlev hcoord ss rows F _ _ _ _ _ Z R C e he
  have hg := (C.tower.withDegree.withWeyl C.ambient.coherent).targetGeometry R.toDescentLaws
    (C.target.incidence ss C.ambient.coherent _)
  have hres := hlev Z R.toDescentLaws C.grading C.lower e hg he
  have ht := Z.transfers R.toDescentLaws C.ambient.data.top
  obtain ⟨U, hU⟩ := C.comparison rows C.transfer ht
  have hr := (hcoord C.layers e C.transfer U (C.sourceGrading ss) C.pieces.2 hU
    (C.image ss rows).2.2.ge hres).1
  refine ⟨hr, ?_⟩
  suffices lift : ∀ g, FixedAuxiliary Z e g → ∃ f : Z.X.tests.Test,
      ∀ j : (Z.main e).rows.regular,
        (Z.main e).rows.row j f = (Z.upper e).tests.orbital j.val g by
    refine ⟨lift, ?_⟩
    intro X Y I _ _ _ _ B hB y
    obtain ⟨source, target, res, onto, hfix, hx, hy⟩ := hB
    obtain ⟨f, hf⟩ := lift (target y) (hfix y)
    obtain ⟨x, rfl⟩ := onto f
    exact ⟨x, (hx x).trans ((congrArg res (funext hf)).trans (hy y).symm)⟩
  intro g hfix
  have hmem : (Z.upper e).tests.classOf g ∈
      LinearMap.range ((LinearMap.proj e).comp C.transfer) := by
    refine hr.ge ?_
    rintro _ ⟨c, hc, rfl⟩
    have htest : c.C.tests g = g := by
      apply Subtype.ext
      funext q
      obtain ⟨p, hp⟩ := c.C.exists_lift q
      exact (c.C.tests_apply g hp).trans (hfix c hc p q hp).symm
    exact (c.onTests R.toDescentLaws g).trans (congrArg (Z.upper e).tests.classOf htest)
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
  refine ⟨f, fun j => ?_⟩
  exact (ht e f j).symm.trans (congrArg ((Z.upper e).tests.eval j.val) hx)

end Langlands.Stabilization.Global
