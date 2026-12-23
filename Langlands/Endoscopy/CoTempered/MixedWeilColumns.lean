import Langlands.Endoscopy.CoTempered.MixedGeometricColumn
import Langlands.Endoscopy.CoTempered.MixedColumnParity
import Langlands.Endoscopy.Parameter.WeilArthurBlock

/-! # Infinitesimal classes and the cuspidal content of the Artin label -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.GeometricColumn
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Correspondence AssemblyWellDefined PadicField.TopologicalData BlockLift
universe u t l
set_option maxHeartbeats 2200000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- Send each constituent in the Artin convention to its geometric cuspidal datum. -/
def cusps : Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) →+
    Multiset (fieldData F E).CuspidalDatum.{max u l,u} :=
  Multiset.mapAddMonoidHom fun b => (ofBasis b).datum c₀

private def traces (w : weilSubgroup F E) :
    Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) →+ ℂ :=
  Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom fun b => (representative b).representation.character w)

private def members : (fieldData F E).Multisegment.{max u l,u} →+
    Multiset (fieldData F E).CuspidalDatum.{max u l,u} :=
  ⟨⟨Multisegment.cuspidalContent,by simp⟩, Multisegment.cuspidalContent_add⟩

private abbrev base (X : ArtinBlock.{u,t} F E) :=
  key (F := F) (E := E) X.weil X.regular

private theorem cusps_base (X : ArtinBlock.{u,t} F E) (hm : X.m = 0) :
    cusps c₀ {base X} = members (artinLabel c₀ X.rep) := by
  rw [X.label]
  change Multiset.map (fun b => (ofBasis b).datum c₀) {base X} =
    Multisegment.cuspidalContent {X.seg c₀}
  rw [Multiset.map_singleton,Multisegment.cuspidalContent_singleton,
    Segment.cuspidalContent_of_length_one _ (congrArg Nat.succ hm)]
  exact congrArg (fun a => ({a} : Multiset _))
    ((ofBasis (base X)).datum_eq c₀ (ofLocal (F := F) (E := E) X.weil X.regular))

private theorem traces_base (X : ArtinBlock.{u,t} F E) (hm : X.m = 0)
    (w : weilSubgroup F E) :
    Matrix.trace (X.rep.val (w,1)).val = traces w {base X} := by
  rw [X.character,ArtinBlock.weight,hm,symChar_zero,pow_zero,mul_one,mul_one]
  change X.weilTrace w = (Multiset.map (fun b => (representative b).representation.character w)
    {base X}).sum
  rw [Multiset.map_singleton,Multiset.sum_singleton]
  exact (ofLocal (F := F) (E := E) X.weil X.regular).trace w

private theorem block (h₀ : IsSupercuspidalCorrespondence _ c₀) (X : ArtinBlock.{u,t} F E) :
    ∃ S : Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)),
      cusps c₀ S = members (artinLabel c₀ X.rep) ∧
      ∀ w, Matrix.trace (X.rep.val (w,(artinNorm F E).diagonal w)).val = traces w S := by
  obtain ⟨ψ,hψ,hl⟩ := X.exists_columns c₀ h₀
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} ψ X.pos
  have he := artinLabel_sum c₀ ψ (fun i => (B.X i).rep) (fun i => (B.X i).pos) B.trace
  have hm (i : Fin B.k) : (B.X i).m = 0 := by
    have h : (B.X i).seg c₀ ∈ artinLabel c₀ ψ := by
      rw [he]
      refine Multiset.mem_sum.mpr ⟨i,Finset.mem_univ i,?_⟩
      rw [(B.X i).label]
      exact Multiset.mem_singleton_self _
    rw [hl] at h
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp h
    exact Nat.succ_injective (congrArg Segment.length ha.symm)
  refine ⟨∑ i, {base (B.X i)},?_,?_⟩
  · have h : members (artinLabel c₀ X.rep) = members (artinLabel c₀ ψ) := by
      rw [hl]
      exact (columnLabel_content _).symm
    rw [h,he,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => cusps_base c₀ (B.X i) (hm i)
  · intro w
    rw [← hψ w 1,B.trace,map_sum]
    exact Finset.sum_congr rfl fun i _ => traces_base (B.X i) (hm i) w

private theorem classes_of_trace (A : ARep nonarchimedean (weilSubgroup F E) n)
    (S : Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)))
    (h : ∀ w, Matrix.trace (diagonalWeil A (artinNorm F E) w).val = traces w S) :
    infinitesimalClasses (aClassOf A) = S := by
  let V (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) :
      ContinuousObjects.{u,0} (weilSubgroup F E) := ⟨representative b,b.2.val.out.property.1⟩
  have hv (b) : weilConstituents (V b) = {b} := by
    rw [weilConstituents_irreducible _ b.2.val.out.property.2]
    exact congrArg (fun a => ({a} : Multiset _)) (basis_ext (Quotient.out_eq b.2.val))
  change matrixConstituents (diagonalWeil A (artinNorm F E)) = _
  rw [diagonalWeil_constituents]
  refine (weilConstituents_of_trace _ S V ?_).trans ?_
  · intro w
    have hw := h w
    simp only [← Matrix.trace_toLin'_eq] at hw
    exact hw
  · simp only [hv]
    exact (Multiset.bind_singleton S id).trans (Multiset.map_id S)

/-- The cuspidal content is the image of the whole infinitesimal multiset. -/
theorem content (h₀ : IsSupercuspidalCorrespondence _ c₀)
    (A : ARep nonarchimedean (weilSubgroup F E) n) (hn : 0 < n) :
    cusps c₀ (infinitesimalClasses (aClassOf A)) = (rowLabel c₀ A).cuspidalContent := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} (associatedArtinRep A) hn
  choose S hs ht using fun i => block c₀ h₀ (B.X i)
  have he : infinitesimalClasses (aClassOf A) = ∑ i, S i := by
    apply classes_of_trace
    intro w
    change Matrix.trace ((associatedArtinRep A).val (w,(artinNorm F E).diagonal w)).val = _
    rw [B.trace,map_sum]
    exact Finset.sum_congr rfl fun i _ => ht i w
  change _ = members (artinLabel c₀ (associatedArtinRep A))
  rw [he,artinLabel_sum c₀ _ (fun i => (B.X i).rep) (fun i => (B.X i).pos) B.trace,
    map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => hs i

/-- All inputs on individual Weil classes follow from the supercuspidal
correspondence together with its compatibility with the pinned twist. -/
def weilColumns (r : RowContext.{u,t,l} F E)
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    (h₀ : IsSupercuspidalCorrespondence _ c₀)
    (hmatch : ∀ b (B : GeometricColumn.{u,t} b) (C : GeometricColumn.{u,t} (r.weilDual b)),
      r.Matched (B.datum c₀) (C.datum c₀)) : r.WeilColumns c₀ where
  ρ b := (ofBasis b).datum c₀
  faithful := fun _ _ he => faithful _ _ c₀ h₀ he
  matched b := hmatch b _ _
  content := content c₀ h₀

end Langlands.Endoscopy.CoTempered.MixedOperators.GeometricColumn
