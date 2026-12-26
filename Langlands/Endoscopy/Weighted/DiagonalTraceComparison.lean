import Langlands.Endoscopy.Weighted.FineStableReconstruction
import Langlands.Endoscopy.Weighted.DiagonalPlaceComparison

/-! # Ordinary trace inputs on the measured diagonal product -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v a b c w y z
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace LocalData.PeelBlocks
variable {L : E.LocalData A π e} {hd : LeviDirections σ M} {hc : E.HasChamber}
  {he : InvariantFrame σ e} {Place : Type*}

/-- Ordinary counts and twisted trace decompositions for the original datum
and for the trivial datum on all eligible nodes, at every ambient Levi. -/
def TraceCounts (T : L.PeelBlocks.{u,y,z} hd hc he) (b : RegularParameter π ρ S)
    (P : PlacePartition Place) (q d : ℕ) : Prop :=
  ∀ N, ∃ (Y : (hd.cut.centers hd hc he).coset.TraceData N) (B : Y.NodeTraces),
    Y.OriginalCount q d (T.original b P P.whole N) ∧ Y.TraceDecomposition q d ∧
    B.Ordinary q d ((T.family b).values P P.whole) ∧ B.Decomposition q d

theorem whole_of_traceCounts (T : L.PeelBlocks.{u,y,z} hd hc he) (b : RegularParameter π ρ S)
    (P : PlacePartition Place) {q d : ℕ} (hq : q ≠ 0) (ht : T.TraceCounts b P q d) :
    ∀ N, T.original b P P.whole N = T.expansion b P P.whole N := by
  intro N
  obtain ⟨Y, B, ho, heq, hK, hdec⟩ := ht N
  have hs := B.stableCount (hd.cut.centers hd hc he).admitted hq hK hdec
  exact Y.expansion hq _ ((T.family b).values P) P.whole ho heq hs

end LocalData.PeelBlocks

namespace DiagonalModel

/-- The two ordinary trace calculations for the diagonal finite product.
Use the cardinality of the constant field and allow a common half degree. -/
def TracePlaces {r : ℕ} [NeZero r] (B : E.DiagonalModel π r) (L : E.LocalData A π e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
    (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (N m : ℕ) : Prop :=
  ∀ {Z : ToralPoint D (SeparableClosure F)} {J : B.Jet Z N}
    (R : TameResultant B.k D.datum E.endoscopicDatum) {x} (hx : J.Sections m x)
    (ht : Transverse.{u,v,u} B R x), B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) →
    ∀ (T : B.BranchList p hx) (b : RegularParameter π ρ S), B.Represents x b → b.Integral →
      ∃ d, ((LocalData.LocalFactor.product he (T.factors L hw hg hc he H R ht)).blocks h hi).TraceCounts
        b (branchPartition T.places.length) (Nat.card B.k) d

theorem placeComparison_of_tracePlaces {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
    {hc : E.HasChamber} {he : InvariantFrame σ e} {H : AuxiliaryInputs.{u,v,a,b,c,w} p}
    {h : L.U.Normalized} {hi : ∀ i, (L.Ui i).Normalized} {N m : ℕ}
    (tr : B.TracePlaces L hw hg hc he H h hi N m) : B.PlaceComparison L hw hg hc he H h hi N m := by
  intro Z J R x hx ht hbound T b hb hbi
  obtain ⟨d, htr⟩ := tr R hx ht hbound T b hb hbi
  exact LocalData.PeelBlocks.whole_of_traceCounts _ _ _ Nat.card_pos.ne' htr

end DiagonalModel
end Langlands.Endoscopy.Weighted.RootInduction
