import Langlands.Endoscopy.TwistedAubert.GroupedPullback
import Langlands.Endoscopy.TwistedAubert.ColumnSocle
import Langlands.Algebra.MultisetOfFn
import Langlands.Group.GL.AdjacentMergeShape

/-! # Cuspidal words for grouped rows and their pinned pullbacks -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear NormalizedIntertwining TwistedGL PadicField.TopologicalData
universe u v w
variable {n : ℕ} {B M : BlockShape n}

namespace RowRefinement
variable (R : RowRefinement B M)

abbrev word (i : Fin M.length) (k : Fin (R.inner i).length) : Fin B.length := R.index ⟨i,k⟩

theorem word_injective (i : Fin M.length) : Function.Injective (R.word i) := by
  intro k l he
  have h := R.index.injective he
  exact eq_of_heq (Sigma.mk.inj h).2

theorem word_sum {α : Type*} [AddCommMonoid α] (ρ : Fin B.length → α) (i : Fin M.length) :
    ∑ k, ρ (R.word i k) = ∑ j, if R.row j = i then ρ j else 0 := by
  rw [← Equiv.sum_comp R.index, Fintype.sum_sigma]
  simp only [row_index]
  rw [Finset.sum_eq_single i]
  · simp [word]
  · intro b _ hb
    simp [hb]
  · simp

end RowRefinement

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {a b d m l : ℕ}
local notation "D" => E.canonicalTopologicalData
local instance rowTopology : TopologicalSpace E.Carrier := (D).topology
local instance rowTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

namespace ZeroParameter

theorem related_cast (h : a = b) (A : SmoothRep.{0,u,v} ℂ (GeneralLinear b E.Carrier)) :
    Related (E := E) h (h.symm ▸ A) A := by
  subst a
  exact ⟨Representation.Equiv.refl _⟩

theorem related_paired_cast (h : a = b) (e : d = b)
    (A : SupercuspidalRep.{u,v} (F := E.Carrier) (n := b))
    (U : SupercuspidalRep.{u,v} (F := E.Carrier) (n := d))
    (f : let V : SupercuspidalRep.{u,v} (F := E.Carrier) (n := b) := e ▸ U
         Nonempty (V.obj.representation.Equiv
           (A.obj.representation.comp (glTwist c b hc).toMonoidHom))) :
    Related (E := E) (h.trans e.symm)
      (SmoothRep.pullback (glTwistContinuous c a hc hcont) (h.symm ▸ A.obj)) U.obj := by
  subst a d
  obtain ⟨g⟩ := f
  exact ⟨g.symm⟩

end ZeroParameter

namespace GLComplex.Columns
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)

/-- An actual realization by the ordered list of singleton segment factors indexed by `f`.
The order need not be a precedence order. -/
def IsWord (U : SmoothRep.{0,u,max u v} ℂ (GeneralLinear d E.Carrier)) (f : Fin m → Fin L.k) : Prop :=
  ∃ h : ∑ k, (L.ρ (f k)).rank = d, Nonempty (U.representation.Equiv
    (SegmentProductDatum.ofCuspidals (D) (L.ρ ∘ f) h (fun k => L.A (f k))).induced.representation)

set_option maxHeartbeats 1600000 in
theorem word_of_product (U : SmoothRep.{0,u,max u v} ℂ (GeneralLinear d E.Carrier))
    (C : BlockShape d) (π : Blocks.{u,max u v} D C) (s : Fin C.length → ℂ) (hs : s = 0)
    (e : U.representation.Equiv (NormalizedIntertwining.induced D C π s).representation)
    (f : Fin C.length → Fin L.k) (h : ∀ k, ∃ a : C.size k = (L.ρ (f k)).rank,
      ZeroParameter.Related (E := E) a (π k) (L.A (f k)).obj) : L.IsWord U f := by
  have total : ∑ k, (L.ρ (f k)).rank = d :=
    (Finset.sum_congr rfl (fun k _ => (h k).choose.symm)).trans C.sum_eq
  let B := (D).cuspidalShape (L.ρ ∘ f) total
  let τ : Blocks.{u,max u v} D B := fun k => (L.A (f k)).obj
  have he : C = B := BlockShape.ext_of_size rfl fun k => (h k).choose
  obtain ⟨g,_⟩ := ZeroParameter.compare π τ he s hs h
  let z := (D).normalizedProductInducedEquiv B (zeroTwistEquiv D τ)
  let w := SegmentProductDatum.ofCuspidalsInducedIso (D) (L.ρ ∘ f) total (fun k => L.A (f k))
  exact ⟨total,⟨((e.trans g).trans z).trans (SmoothRep.equivOfIso w.symm)⟩⟩

variable (R : RowRefinement L.shape M)

set_option maxHeartbeats 1200000 in
private def zeroProduct (S : Geometric.BlockRefinement M)
    (π : ∀ j, Blocks.{u,max u v} D (S j)) (i : Fin M.length) :
    (rowInductions (E := E) S (fun j => FiniteTensor.externalSmoothObject (π j)) i).representation.Equiv
      (NormalizedIntertwining.induced D (S i) (π i) 0).representation :=
  ((D).normalizedProductInducedEquiv (S i) (zeroTwistEquiv D (π i))).symm

private theorem row_coefficients :
    Parabolic.orderedRefinementTensorFactors E D L.shape M R.inner R.index R.size L.blocks =
      fun j => FiniteTensor.externalSmoothObject (L.rowBlocks R j) := rfl

set_option maxHeartbeats 1500000 in
private def rowZero (i : Fin M.length) : (L.groupedBlocks R i).representation.Equiv
    (NormalizedIntertwining.induced D (R.inner i) (L.rowBlocks R i) 0).representation := by
  unfold groupedBlocks
  rw [L.row_coefficients R]
  exact zeroProduct R.inner (L.rowBlocks R) i

set_option maxHeartbeats 1800000 in
theorem row_word (i : Fin M.length) : L.IsWord (L.groupedBlocks R i) (R.word i) := by
  refine L.word_of_product _ (R.inner i) (L.rowBlocks R i) 0 rfl (L.rowZero R i) _ ?_
  intro k
  exact ⟨R.size ⟨i,k⟩, ZeroParameter.related_cast (R.size ⟨i,k⟩) (L.A (R.word i k)).obj⟩

set_option maxHeartbeats 1600000 in
theorem pulled_row_word {σ : Equiv.Perm (Fin L.shape.length)} (hp : L.PairedBy c hc σ)
    (i : Fin M.length) :
    L.IsWord (SmoothRep.pullback (glTwistContinuous c (M.size i) hc hcont) (L.groupedBlocks R i))
      (fun k : Fin (R.inner i).length => σ (R.word i k.rev)) := by
  let C := R.inner i
  let π := L.rowBlocks R i
  let τ := thetaBlocks E c hc hcont C π
  obtain ⟨P⟩ := (pinnedPullback E c hc hcont C π 0).1
  let e := CuspidalSupport.equivComp (L.rowZero R i) (glTwist c (M.size i) hc).toMonoidHom
  have hs : thetaParameter (0 : Fin C.length → ℂ) = 0 := by
    funext k
    simp [thetaParameter]
  refine L.word_of_product _ C.reverse τ _ hs (e.trans P.equiv) _ ?_
  intro k
  obtain ⟨a,ha⟩ := hp (R.word i k.rev)
  exact ⟨(R.size ⟨i,k.rev⟩).trans a.symm,
    ZeroParameter.related_paired_cast c hc hcont (R.size ⟨i,k.rev⟩) a
      (L.A (R.word i k.rev)) (L.A (σ (R.word i k.rev))) ha⟩

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
