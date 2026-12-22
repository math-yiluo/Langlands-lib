import Langlands.Endoscopy.Weighted.PairedInducedBlocks

/-! # Measured blocks retaining the specified positive local rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Classical
open scoped NNReal ENNReal

universe z u x y v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Place : Type z}

namespace StableLieFamily
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  {e : V ≃ₗ[ℝ] RealCocharacters D} (L : StableLieFamily h π e)
  (hd : LeviDirections σ S) (he : InvariantFrame σ e)

/-- Class coefficients converting the given quotient measures to the
normalization in which the positive subgroup has mass one. -/
def positiveCoefficients (b : RegularParameter π σ S) (i : (trivial h).Row) : (L.data b i).C → ℂ :=
  fun c => (((L.measures b i).dt c ((L.data b i).positiveSet c)).toNNReal : ℂ)

/-- The additional measured blocks. At the ambient Levi only the auxiliary
block is supplied, since the local model fixes the retained one. -/
structure AuxBlocks where
  pinning : ∀ i, (L.Ci i).Integral
  auxiliary : ∀ i, LeviBlock.{w,x,y} ((L.Ci i).invariantCut.fixedRow
    ((trivial h).directions L.A hd (hd.chamber h) i) (he.induced (trivial h) L.A i) ⊤)
  lower : ∀ N : hd.cut.Interval, N ≠ ⊤ → ∀ R, (hd.cut.cuts (trivial h)).Admits N R →
    InducedBlocks.{u,x,y} σ R e

namespace AuxBlocks
variable {L hd he} (T : L.AuxBlocks.{u,x,y} hd he) (b : RegularParameter π σ S)
  (P : PlacePartition Place)

/-- Keep the given orbital integral, including its classwise measure factor. -/
def top (i : (trivial h).Row) : InducedBlocks.{u,x,y} σ i.val e where
  datum := L.A i
  directions := (trivial h).directions L.A hd (hd.chamber h) i
  invariant := he.induced (trivial h) L.A i
  keep := (L.Ui i).leviBlock (T.pinning i) ((trivial h).directions L.A hd (hd.chamber h) i)
    (he.induced (trivial h) L.A i) (L.parameter b i) (L.positiveCoefficients b i)
  remove := T.auxiliary i

/-- All rows required for the stable recursions at the intermediate Levis. -/
def family : InducedBlockFamily.{u,x,y} hd.cut (trivial h) e where
  row N R hr := if hN : N = ⊤ then
      T.top b ⟨R, by rw [← (hd.cut.cuts (trivial h)).admits_top, ← hN]; exact hr⟩
    else T.lower N hN R hr

theorem family_top (i : (trivial h).Row) (hr : (hd.cut.cuts (trivial h)).Admits ⊤ i.val) :
    (T.family b).row ⊤ i.val hr = T.top b i := by
  simp only [family]
  rw [dite_eq_left True.intro]

theorem keep (i : (trivial h).Row) :
    (T.family b).values P P.keep i.val = L.positiveRow b i := by
  have hr : (hd.cut.cuts (trivial h)).Admits ⊤ i.val := by
    rw [(hd.cut.cuts (trivial h)).admits_top]
    exact i.property
  rw [InducedBlockFamily.values_at _ he P hr, T.family_top b i hr, InducedBlocks.value_keep]
  exact (L.Ui i).leviBlock_value_top (T.pinning i) ((trivial h).directions L.A hd (hd.chamber h) i)
    (he.induced (trivial h) L.A i) (L.parameter b i) (L.positiveCoefficients b i)

end AuxBlocks
end StableLieFamily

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

/-- Form the two measured families in their own coordinates. -/
def localBlocks : Blocks.{u,x,y} M hd he := ⟨T.family b, U.family c, hl, hn⟩

include hl hn in
theorem peels_positive (P : PlacePartition Place)
    (hw : (interval M hd).Matches ((T.family b).values P) ((U.family c).values P) P.whole)
    (hr : (interval M hd).Matches ((T.family b).values P) ((U.family c).values P) P.remove)
    (hb : (localBlocks T U b c hl hn).bottom ≠ 0) :
    (splitting M hd he).Peels.{z} (L.positiveRow b) (N.positiveRow c) := by
  rw [← funext (T.keep b P), ← funext (U.keep c P)]
  exact (localBlocks T U b c hl hn).peels P hw hr hb

end PairedCut
end Langlands.Endoscopy.Weighted
