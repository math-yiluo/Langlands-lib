import Langlands.Endoscopy.Weighted.RemovedProduct
import Langlands.Endoscopy.Weighted.LocalAuxiliaryBlocks
import Langlands.Endoscopy.Weighted.BottomMass

/-! # The standard comparison on a product of auxiliary places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection
open scoped ValuativeRel

universe u x y a b c v w
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace LeviCoset
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : LeviSpaces ι V}
  {I T : Type*} [CommGroup T] [Finite I] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} (C : LeviCoset X)

/-- Endoscopic expansion of a single table of ordinary values. -/
def evaluate (f : Node M → ℂ) (L : ι) : ℂ :=
  C.endoscopic (fun _ : Set Unit => f) ∅ L

theorem endoscopic_eq {Place : Type*} (J : Set Place → Node M → ℂ) (W : Set Place) (L : ι) :
    C.endoscopic J W L = C.evaluate (J W) L := rfl

theorem evaluate_congr (ha : C.Admitted) {f g : Node M → ℂ} (L : ι)
    (hf : ∀ R, X.admits L R → f R = g R) :
    C.evaluate f L = C.evaluate g L := by
  apply congrArg (C.lifts L).expand
  funext q
  apply D.stable_of_reconstruct (X.admits L) (X.closed L) f
    ((D.tower (D.finiteLifts M)).stable g) _ _ (ha L q)
  intro R hr
  rw [D.reconstruct_stable, hf R hr]

end LeviCoset

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

theorem InvariantCut.evaluate_convolution (k : InvariantCut σ M) (he : InvariantFrame σ e)
    (H : (k.cuts E).Centers (k.spaces e)) (f g : Node S → ℂ) (L : k.Interval) :
    H.coset.evaluate (k.convolution E e f g) L =
      ∑ A, ∑ B, ((k.fixedSpaces e).d L A B : ℂ) * H.coset.evaluate f A * H.coset.evaluate g B := by
  let P : PlacePartition Bool := ⟨{true}, {false}, by simp, by simp, by simp⟩
  have ht := H.coset.splitsOn H.admitted P _ (k.convolution_ordinary he H P f g) L
  simpa only [LeviCoset.endoscopic_eq, PlacePartition.assemble_whole, PlacePartition.assemble_keep,
    PlacePartition.assemble_remove, k.d_fixedSpaces] using ht

namespace RootInduction.LocalData.Auxiliary
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {A : InducedDiagram E} {L : E.LocalData A π e} {p : ℕ} [Fact p.Prime] [CharP F p]
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}
  (X Y : L.Auxiliary.{u,x,y} hw hg hc he)

/-- A measured product in the original group and in every induced row. -/
def product : L.Auxiliary.{u,x,y} hw hg hc he where
  remove := X.remove.product Y.remove (L.C.invariantCut.hasRows L.C.leviDirections he)
  induced i := (X.induced i).product (Y.induced i) ((L.Ci i).invariantCut.hasRows _ _)
  lower N hn R hr := (X.lower N hn R hr).product (Y.lower N hn R hr)
    ((L.lowerModel hw hg hc N R hr).C.invariantCut.hasRows _ _)

/-- A comparison on the auxiliary places alone, independent of the retained
parameter. Each face has the value assigned to its subsystem by one table. -/
structure Comparison where
  values : Node S → ℂ
  induced : ∀ i B, (X.induced i).value B = values ((A i).nodeAt B)
  lower : ∀ N hn R hr B, (X.lower N hn R hr).value B =
    values ((L.lowerModel hw hg hc N R hr).datum.nodeAt B)
  expansion : ∀ N, X.remove.value N =
    (L.C.invariantCut.centers L.C.leviDirections hc he).coset.evaluate values N
  nonzero : X.remove.value ⊥ ≠ 0

variable {X Y}

def Comparison.product (s : X.Comparison) (t : Y.Comparison) : (X.product Y).Comparison where
  values := L.C.invariantCut.convolution E e s.values t.values
  induced i B := by
    have hr : (L.C.invariantCut.cuts E).Admits ⊤ i.val := by
      rw [(L.C.invariantCut.cuts E).admits_top]
      exact i.property
    exact (A i).product_nodeAt L.C.invariantCut E he hr (X.induced i) (Y.induced i)
      (s.induced i) (t.induced i) B
  lower N hn R hr B :=
    (L.lowerModel hw hg hc N R hr).datum.product_nodeAt L.C.invariantCut E he hr
      (X.lower N hn R hr) (Y.lower N hn R hr) (s.lower N hn R hr) (t.lower N hn R hr) B
  expansion N := by
    rw [L.C.invariantCut.evaluate_convolution he]
    unfold Auxiliary.product
    simp only [LeviBlock.product_value, s.expansion, t.expansion]
  nonzero := by
    change (X.remove.product Y.remove (L.C.invariantCut.hasRows L.C.leviDirections he)).value ⊥ ≠ 0
    rw [LeviBlock.product_bot]
    exact mul_ne_zero s.nonzero t.nonzero

variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
  (b : RegularParameter π ρ S) {Place : Type*} (P : PlacePartition Place)

theorem Comparison.removedValues (s : X.Comparison) :
    ((X.blocks h hi).family b).RemovedValues s.values := by
  intro N R hr
  let Q : InducedBlocks.{u,x,y} ρ R e → Prop := fun B =>
    ∀ A, B.remove.value A = s.values (B.datum.nodeAt A)
  change Q (((X.blocks h hi).family b).row N R hr)
  simp only [PeelBlocks.family]
  by_cases hN : N = ⊤
  · rw [dite_eq_left hN]
    exact s.induced ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hN]; exact hr⟩
  · rw [dite_eq_right hN]
    exact s.lower N hN R hr

theorem Comparison.compares (s : X.Comparison)
    (whole : ∀ N, (X.blocks h hi).original b P P.whole N =
      (X.blocks h hi).expansion b P P.whole N) :
    X.Compares h hi b P := by
  have hv := s.removedValues h hi b
  refine ⟨hv.compatible he, whole, ?_, s.nonzero⟩
  intro N
  let H := L.C.invariantCut.centers L.C.leviDirections hc he
  simp only [PeelBlocks.original, InvariantCut.blockValues, PlacePartition.assemble_remove,
    PeelBlocks.expansion, LeviCoset.endoscopic_eq]
  exact (s.expansion N).trans (H.coset.evaluate_congr H.admitted N
    fun R hr => (hv.at_node he P (L := N) (R := R) hr).symm)

/-- A nonempty list of auxiliary places, with its first block distinguished. -/
def productList (X : L.Auxiliary.{u,x,y} hw hg hc he) :
    List (L.Auxiliary.{u,x,y} hw hg hc he) → L.Auxiliary.{u,x,y} hw hg hc he
  | [] => X
  | Y :: Ys => X.product (productList Y Ys)

theorem comparison_productList (Ys : List (L.Auxiliary.{u,x,y} hw hg hc he))
    (hs : ∀ Y ∈ X :: Ys, Nonempty Y.Comparison) :
    Nonempty (X.productList Ys).Comparison := by
  induction Ys generalizing X with
  | nil => exact hs X List.mem_cons_self
  | cons Y Ys ih =>
    obtain ⟨s⟩ := hs X List.mem_cons_self
    obtain ⟨t⟩ := ih (X := Y) fun Z hz => hs Z (List.mem_cons_of_mem _ hz)
    exact ⟨s.product t⟩

theorem equation_of_productList (X : L.Auxiliary.{u,x,y} hw hg hc he)
    (Ys : List (L.Auxiliary.{u,x,y} hw hg hc he))
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (hs : ∀ Y ∈ X :: Ys, Nonempty Y.Comparison)
    (whole : ∀ N, ((X.productList Ys).blocks h hi).original b P P.whole N =
      ((X.productList Ys).blocks h hi).expansion b P P.whole N) :
    L.Equation b := by
  obtain ⟨s⟩ := comparison_productList Ys hs
  exact (X.productList Ys).equation h hi b P hf (s.compares h hi b P whole)

end RootInduction.LocalData.Auxiliary
end Langlands.Endoscopy.Weighted
