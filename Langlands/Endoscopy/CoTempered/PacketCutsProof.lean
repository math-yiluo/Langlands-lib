import Langlands.Endoscopy.CoTempered.PacketCuts
import Langlands.Endoscopy.CoTempered.LocalTowerProof
import Langlands.Endoscopy.CoTempered.PacketStageProof
import Langlands.Endoscopy.CoTempered.StagePathsProof

/-! # Towers from packet presentations closed under one-block cuts -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {H : MaximalTests R}
    {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}

/-- Unpack a stage while its length is still variable. At length one the
full flip gives the reflection at every index of the presentation. -/
private theorem Prepared.facts
    {P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t} (hp : A.Prepared R H P) :
    P.Generated ∧ Nonempty P.Residual ∧ P.Restriction ∧ P.Separated ∧
      (t ≤ 1 → ∀ σ, P.perm σ = 1) ∧
      (t = 1 → ∃ (x : Key K) (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)
        (C : TowerModel R p N S P), R.Realizes p N ∧
          (∀ j, C.word p.flipAll = P.refl j) ∧ H p N S) := by
  cases hp with
  | stage p N S L M T J F hr hm hn he ht =>
    obtain ⟨gen, res, perm, C, _, flip⟩ := (packetStage R p hn).2 A L M T J F N S
    exact ⟨gen, res he, ((localTower R).1 p N S _ C).1 hr,
      stagePaths.{u,v,w,i,g,r,o,o,i,max g (r+1),a}.1 R p A L M T J F N S hm,
      perm, fun h => ⟨_, p, N, S, C, hr, flip h, ht h⟩⟩

/-- The outer stage supplies both restriction for the cut and the maximal test. -/
private theorem Prepared.single
    {P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M 1} (hp : A.Prepared R H P) :
    P.Restriction ∧ SingleStage R H P := by
  obtain ⟨gen, res, rest, _, perm, test⟩ := hp.facts
  obtain ⟨x, p, N, S, C, hr, flip, ht⟩ := test rfl
  exact ⟨rest, gen, res, perm le_rfl, x, p, N, S, C, hr, flip 0, ht⟩

/-- Cut off the last block and recurse on the shorter inner presentation. -/
private theorem ClosedUnderCuts.tower {C : A.Family} (cuts : A.ClosedUnderCuts C)
    (prepared : ∀ {U V : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {n : ℕ}
      (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U V n), C P → A.Prepared R H P)
    (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t) (hp : C P) :
    ∃ Z : Tower P, Z.GLNormalization ∧ Z.Covered R H := by
  induction t generalizing M with
  | zero =>
    obtain ⟨gen, ⟨res⟩, rest, _, perm, _⟩ := (prepared P hp).facts
    exact ⟨.empty P gen res rest (perm (Nat.zero_le 1)), True.intro, True.intro⟩
  | succ t ih =>
    cases t with
    | zero =>
      exact ⟨.single P, True.intro, (prepared P hp).single.2⟩
    | succ t =>
      obtain ⟨gen, ⟨res⟩, rest, sep, _, _⟩ := (prepared P hp).facts
      obtain ⟨⟨Q, norm⟩, U, I, O, hi, ho, ⟨maps⟩⟩ := cuts P hp
      obtain ⟨outer, test⟩ := (prepared O ho).single
      obtain ⟨stages⟩ := stagePaths.{u,v,w,i,g,r,o,o,i,max g (r+1),a}.2 P I O sep outer maps
      obtain ⟨inner, gl, covered⟩ := ih I hi
      exact ⟨.more P I O gen res rest Q stages inner, ⟨norm, gl⟩, test, covered⟩

end PacketCoordinates

/-- Use the model of the prescribed splitting at the root of the tower. -/
theorem packetCuts : PacketCutsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R H A x p N S h
  obtain ⟨hn, C, L, M, T, J, F, root, cuts, prepared⟩ := h
  obtain ⟨Z, gl, covered⟩ := cuts.tower prepared (J.stage N F S) root
  obtain ⟨_, _, _, model, _⟩ := (packetStage R p hn).2 A L M T J F N S
  exact ⟨A.blocks, L.level, M.level, J.stage N F S, Z, ⟨model⟩, gl, covered⟩

end Langlands.Endoscopy.CoTempered
