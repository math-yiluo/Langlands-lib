import Langlands.GroupScheme.Loop.LoopClassDescent
import Langlands.GroupScheme.Loop.PowerSeriesFlat
import Langlands.GroupScheme.Loop.TransitionCocycle
import Langlands.GroupScheme.Loop.FramedCocycle

/-! # Effective descent of framed loop classes -/

universe u

namespace Langlands.GroupScheme.Loop

/-- A compatible loop class over a faithfully flat extension of Noetherian coefficient
algebras is the pullback of a framed torsor class. -/
theorem loopClassDescent : LoopClassDescentStatement.{u} := by
  intro K _ G _ _ A B _ _ f hflat g y hg
  have hf : (discMap f).toRingHom.FaithfullyFlat :=
    faithfullyFlat_powerSeries_map f.hom.toRingHom hflat
  exact exists_class_of_cocycle G f hf g (exists_transition_cocycle G f hf g hg)

end Langlands.GroupScheme.Loop
