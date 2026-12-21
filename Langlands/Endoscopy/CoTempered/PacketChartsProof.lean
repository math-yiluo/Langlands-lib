import Langlands.Endoscopy.CoTempered.PacketCharts
import Langlands.Endoscopy.CoTempered.PacketStageProof
import Langlands.Endoscopy.CoTempered.PacketCutsProof

/-! # Towers for prescribed splittings from packet charts -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates

universe u v w i g r o a

/-- Taking all models in the charts gives a family closed under cuts that contains
    the stage of each prescribed realization. -/
theorem packetChartsOf (stage : PacketStageStatement.{u,v,w,i,g,r,o,a})
    (cuts : PacketCutsStatement.{u,v,w,i,g,r,o,a}) : PacketChartsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R G H A Y factor rows x hx p N hN S
  have someModel : ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}
      {d : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop},
      AtParabolic Y d → ∃ P, d P := by
    intro L M t d hd
    cases hd with
    | chart y hy q =>
      obtain ⟨compat, _, data⟩ := rows y hy
      obtain ⟨n, hn⟩ := compat q
      obtain ⟨s⟩ := hn.1
      obtain ⟨T⟩ := (stage R q (data q).1).1
      exact ⟨_, T, n, s, hn, rfl⟩
  let C : A.Family := fun {_ _ _} P => ∃ d, AtParabolic Y d ∧ d P
  have closed : A.ClosedUnderCuts C := by
    intro L M t P hP
    obtain ⟨d, hd, h⟩ := hP
    obtain ⟨U, i₀, o₀, hi, ho, maps⟩ := factor d hd
    obtain ⟨I, hI⟩ := someModel hi
    obtain ⟨O, hO⟩ := someModel ho
    obtain ⟨perm, compare⟩ := maps P h
    exact ⟨perm, U, I, O, ⟨i₀, hi, hI⟩, ⟨o₀, ho, hO⟩, compare I O hI hO⟩
  -- Use the specified counts and splitting at the root.
  have norm := ((rows x hx).2.2 p).1
  obtain ⟨T⟩ := (stage R p norm).1
  let X := Y x hx p
  apply cuts R H A p N S
  refine ⟨norm, C, X.source, X.target, T, X.lift T, X.blocks,
    ⟨_, .chart x hx p, T, N, S, hN, rfl⟩, closed, ?_⟩
  intro L M t P hP
  obtain ⟨d, hd, h⟩ := hP
  cases hd with
  | chart y hy q =>
    obtain ⟨V, n, s, hn, rfl⟩ := h
    obtain ⟨_, free, data⟩ := rows y hy
    obtain ⟨hq, he, htest⟩ := data q
    let Z := Y y hy q
    exact .stage q n s Z.source Z.target V (Z.lift V) Z.blocks hn free hq he
      (fun ht => htest ht n hn s)

/-- Every realized splitting in range has a normalized tower covered by the one-block tests. -/
theorem packetCharts : PacketChartsStatement.{u,v,w,i,g,r,o,a} :=
  packetChartsOf packetStage packetCuts

end Langlands.Endoscopy.CoTempered
