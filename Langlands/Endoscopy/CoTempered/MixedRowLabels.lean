import Langlands.Endoscopy.CoTempered.MixedOrderedModel
import Langlands.Endoscopy.CoTempered.MixedSegmentRows
import Langlands.Representation.Classification.SquareIntegrableBlockInductionProof
import Langlands.Representation.Classification.SegmentSpecialSquareIntegrabilityCriterionProof

/-! # Mixed row identifications from the diagonal and Speh labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open _root_.CategoryTheory GeneralLinear Langlands.Classification
open Langlands.Classification.SpehPair Langlands.Classification.SegmentCenter
open PadicField.TopologicalData TwistedAubert.GLComplex
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
universe u t l
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {H : K.TopologicalData} {n : ℕ}

/-- A positive-rank induction of centered segment heads is tempered. -/
theorem OrderedModel.tempered {M : H.Multisegment.{max u l,u}}
    {X : letI := H.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)}
    (x : OrderedModel M X) (hn : 0 < n) (hc : ∀ C ∈ M, HasCenter C 0) :
    letI := H.topology; H.IsTempered X.representation := by
  let := H.topology
  obtain ⟨d,rfl,_,hh,⟨i⟩⟩ := x
  apply (H.isTempered_iff_of_equiv (SmoothRep.equivOfIso i)).mp
  refine (squareIntegrableBlockInduction.{u,l} K H n hn d.shape d.blocks ?_).2.2
  intro j
  have hj := hc (d.segments j) (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩))
  have hu : IsUnitarizable (d.blocks j).representation := by
    apply Original.unitary_speh hj (Nat.zero_lt_succ 0) (d.segments j).degree_pos
    refine ⟨singleDatum (d.segments j) (d.blocks j),?_,singleDatum_isPrecedenceOrdered _ _,
      fun _ => hh j,?_⟩
    · rw [singleDatum_multisegment]
      simp [spehSegmentMultisegment,List.ofFn_succ]
    · exact IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso (singleDatumInducedIso _ _)).symm
        (isIrreducibleHead_self _ (hh j).isIrreducible)
  have hs := segmentSpecialSquareIntegrabilityCriterion.{u,l} K H _ _ (hh j).isSegmentQuotient
  exact ⟨(hh j).isIrreducible,hs.2.mpr hu,hu⟩

variable {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {d : Fin n → ℕ} {D R : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (diag : ArthurRow.{u,t,l} σ hσ ψ c D) (src : ArthurRow.{u,t,l} σ hσ ψ c R)
    {M N : (fieldData F E).Multisegment.{max u l,u}}

theorem RowModels.ofLabels {X Y : MixedSign.Space.{u,max u l} F E (∑ j, d j)}
    (x : OrderedModel M X) (y : OrderedModel N Y)
    (hi : letI := (fieldData F E).topology; X.IsIrreducible)
    (hc : ∀ C ∈ M, HasCenter C 0) (hx : M.IsLanglandsHead diag.rep)
    (hy : N.IsLanglandsHead src.rep) : Nonempty (RowModels diag src X Y) := by
  let := (fieldData F E).topology
  obtain ⟨i⟩ := x.irreducibleEquiv hx hi
  obtain ⟨j⟩ := src.normalized.orderedEquiv src.pos hy y
  exact ⟨⟨((fieldData F E).isTempered_iff_of_equiv i).mpr (x.tempered diag.pos hc),i,j⟩⟩

namespace SegmentRow
variable {e b a : ℕ} {B : MixedSign.Space.{u,max u l} F E e} (g : SegmentRow.{u,l} B)
    (hg : HasCenter g.seg 0)

abbrev diagonalLabel := (Diagonal.datum g.seg).multisegment
abbrev sourceLabel := spehSegmentMultisegment g.seg 2

include hg in
theorem orderedKernel (h₀ : e+e = b) : OrderedModel g.diagonalLabel (g.kernel h₀) := by
  apply OrderedModel.rankCast
  refine ⟨Diagonal.datum g.seg,rfl,?_,Diagonal.heads g.seg,⟨Iso.refl _⟩⟩
  intro i j _
  have h (k : Fin (Diagonal.datum g.seg).length) := Diagonal.centered g.seg hg _
    (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k,rfl⟩))
  exact (h i).not_precedes_of_lt (h j) (by norm_num)

theorem orderedMiddle (h₀ : e+e = b) : OrderedModel g.sourceLabel (g.middle h₀) := by
  apply OrderedModel.rankCast
  have h := Diagonal.head g.seg g.rep g.head g.langlands
  exact ⟨Diagonal.pair g.seg g.rep,rfl,h.1,h.2.1,⟨Iso.refl _⟩⟩

include hg in
theorem kernelEquiv (h₀ : e+e = ∑ j, d j) (hx : g.diagonalLabel.IsLanglandsHead diag.rep) :
    letI := (fieldData F E).topology
    Nonempty (diag.rep.representation.Equiv (g.kernel h₀).representation) :=
  (g.orderedKernel hg h₀).irreducibleEquiv hx (g.original h₀).simpleX

include hg in
theorem singleModels (h₀ : e+e = ∑ j, d j) (hx : g.diagonalLabel.IsLanglandsHead diag.rep)
    (hy : g.sourceLabel.IsLanglandsHead src.rep) :
    Nonempty (RowModels diag src (g.kernel h₀) (g.middle h₀)) :=
  RowModels.ofLabels diag src (g.orderedKernel hg h₀) (g.orderedMiddle h₀)
    (g.original h₀).simpleX (Diagonal.centered g.seg hg) hx hy

include hg in
theorem familyModels {P : MixedSign.Space.{u,max u l} F E a} (ha : 0 < a) (hb : 0 < b)
    (h₀ : e+e = b) (f : b+a = ∑ j, d j) (hP : M.IsLanglandsHead P)
    (hM : ∀ C ∈ M, HasCenter C 0)
    (hx : (M + g.diagonalLabel).IsLanglandsHead diag.rep)
    (hy : (M + g.sourceLabel).IsLanglandsHead src.rep) :
    Nonempty (RowModels diag src (rightModel f (g.kernel h₀) P) (rightModel f (g.middle h₀) P)) := by
  have hc := Diagonal.centered g.seg hg
  have w := OrderedModel.centered hP hM
  have x := (g.orderedKernel hg h₀).product w hb ha (fun A hA C hC =>
    (hc A hA).not_precedes_of_lt (hM C hC) (by norm_num))
  have y := (g.orderedMiddle h₀).product w hb ha (by
    intro A hA C hC
    obtain ⟨i,hi,hi'⟩ := SpehPair.HasCenter.of_mem_spehSegmentMultisegment hg hA
    apply HasCenter.not_precedes_of_lt hi' (hM C hC)
    have : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
    norm_num
    linarith)
  rw [add_comm M] at hx hy
  refine RowModels.ofLabels diag src (x.rankCast f) (y.rankCast f)
    (g.familySequence h₀ ha f hg hP hM).simpleX ?_ hx hy
  intro C hC
  exact (Multiset.mem_add.mp hC).elim (hc C) (hM C)

end SegmentRow
end Langlands.Endoscopy.CoTempered.MixedOperators
