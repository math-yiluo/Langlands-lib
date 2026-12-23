import Langlands.Endoscopy.Weighted.PairedLocalBlocks
import Langlands.Endoscopy.Weighted.UnitBlocks

/-! # Transport of base masses between induced rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Classical

universe z u x y v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace InducedBlockFamily
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {H : IsLevi D σ S}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ S}
  (I : InducedBlockFamily.{u,x,y} h (trivial H) e)

/-- The two ordinary integrals in the base row, before stable subtraction. -/
def baseValues : ℂ × ℂ :=
  let C := h.cuts (trivial H)
  let B := I.row ⊥ (C.face ⊥).roots (C.admits_roots ⊥)
  (B.keep.value ⊤, B.remove.value ⊤)

theorem baseValues_eq {he : InvariantFrame σ e} (hc : I.Compatible he)
    {L : h.Interval} {R : Node S} (hr : (h.cuts (trivial H)).Admits L R) :
    I.baseValues = ((I.row L R hr).keep.value ⊥, (I.row L R hr).remove.value ⊥) := by
  let C := h.cuts (trivial H)
  let B := I.row L R hr
  have ha (A : h.Interval) (N : Node S) (hn : C.Admits A N) (heq : N = (C.face ⊥).roots) :
      I.baseValues = ((I.row A N hn).keep.value ⊤, (I.row A N hn).remove.value ⊤) := by
    subst N
    have hu := h.admits_unique he hn (C.admits_roots ⊥)
    subst A
    rfl
  let Z := (⊥ : B.directions.cut.Interval)
  rw [ha _ _ (B.datum.nodeAt_admits h (trivial H) he hr Z) (Subtype.ext B.datum.push_base)]
  exact Prod.ext (hc L R hr Z).1 (hc L R hr Z).2

end InducedBlockFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ} {Place : Type z}

namespace StableLieFamily.AuxBlocks
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {hd : LeviDirections σ S} {he : InvariantFrame σ e}
  {L : StableLieFamily h π e} (T : L.AuxBlocks.{u,x,y} hd he) (b : RegularParameter π σ S)

theorem base_auxiliary (hc : (T.family b).Compatible he) (i : (trivial h).Row) :
    (T.family b).baseValues.2 = (T.auxiliary i).value ⊥ := by
  have hr : (hd.cut.cuts (trivial h)).Admits ⊤ i.val := by
    rw [(hd.cut.cuts (trivial h)).admits_top]
    exact i.property
  rw [(T.family b).baseValues_eq hc hr, T.family_top b i hr]
  rfl

end StableLieFamily.AuxBlocks

namespace PairedCut
variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A} {hd : LeviDirections ρ.first M.first}
  {he : InvariantFrame ρ.first e} {L : StableLieFamily M.levi₁ π e}
  {N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
  (T : L.AuxBlocks.{u,x,y} hd he)
  (U : N.AuxBlocks.{u,x,y} (hd.paired M) ((invariantFrame_realPush_iff ρ e).mp he))
  (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second)
  (hl : (T.family b).Compatible he)
  (hn : (U.family c).Compatible ((invariantFrame_realPush_iff ρ e).mp he))

include hl hn in
theorem localBlocks_bottom : (localBlocks T U b c hl hn).bottom =
    (T.auxiliary (full M.levi₁)).value ⊥ := T.base_auxiliary b hl _

include hl hn in
theorem peels_positive_of_support (P : PlacePartition Place)
    (hw : (interval M hd).Matches ((T.family b).values P) ((U.family c).values P) P.whole)
    (hr : (interval M hd).Matches ((T.family b).values P) ((U.family c).values P) P.remove)
    (hp : (T.auxiliary (full M.levi₁)).block.PositiveMassSupport) :
    (splitting M hd he).Peels.{z} (L.positiveRow b) (N.positiveRow c) := by
  apply peels_positive T U b c hl hn P hw hr
  rw [localBlocks_bottom]
  exact LeviBlock.value_bot_ne_zero _ hp

end PairedCut
end Langlands.Endoscopy.Weighted
