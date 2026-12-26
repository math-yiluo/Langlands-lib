import Langlands.Endoscopy.Global.Setting

/-! # Extending a dual model from a quasi-split component -/

open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

/-- Use one matrix L-group for all members of the global inner family and
restrict it along the closure map at each place of the quasi-split component.
The model on the given component is preserved, including its torus embeddings. -/
def AuxiliaryDualModelsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : GlobalKGroup F) (i : H.Index),
    IsQuasiSplit (H.component i).G →
    ∀ (L : MatrixLGroup (Field.absoluteGaloisGroup F))
      (M : DualModel F (H.component i).G L),
      (∃ models : ∀ j, DualModel F (H.component j).G L, models i = M) ∧
      ∀ v : Place F, Nonempty (DualModel (AtPlace F v)
        ((H.localGroup v).component ((H.localization v).index i)).G
        (L.weilPullback (H.localization v).closure.res.toMonoidHom))

end Langlands.Endoscopy.Global
