import Langlands.Stabilization.Global.SimpleGlobal

/-! # Realizing the prescribed member in a compatible global family -/

noncomputable section
set_option autoImplicit false
open Langlands.Global

namespace Langlands.Stabilization.Global

theorem simpleGlobal : SimpleGlobalStatement := by
  intro H F _ _ K _ _ _ A N Z E W _ _ L a B P C' J ha hs e τ D hn hi hf
  have joint : D.joint.Lifts := by
    obtain ⟨I, J', Q, idx, C, S, _, _, ⟨M⟩⟩ := hi
    exact (H.infinite C).2 D.joint M
  have finite : ∀ p, (D.place p).Lifts := by
    intro p
    let : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
    let : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
      FiniteCompletion.isNonarchimedeanLocalField p
    let : CharZero (FiniteCompletion F p) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F p)).injective
    obtain ⟨V, R, T, d, hd, hp⟩ := hf p
    exact (H.finite H.levi H.coordinate H.descent H.comparison T d hd).2.2 (D.place p) hp
  have lift := H.blocks H.tests H.slices H.product H.levels H.restricted H.assembly
    D hn joint finite
  obtain ⟨surj, embeds⟩ := (H.family H.levels H.projection B J.datum J.ell J.σ ha hs).2.2.2.1
    e.val lift
  refine ⟨lift, surj, ?_, embeds⟩
  intro g
  obtain ⟨Y, hY⟩ := surj g
  obtain ⟨f,hf⟩ := Y.property.2
  exact ⟨f, Y, hf, hY⟩

end Langlands.Stabilization.Global
