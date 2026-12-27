import Langlands.Endoscopy.Classification.ArthurCosets

/-! # Parabolic coordinates and linked coset expansions in degree induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local HarmonicAnalysis MeasureTheory MeasureTheory.Measure SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}

namespace ProperInduction
variable (p : B.ProperInduction x) (D : B.Transfers.{u,v,w,i,g,max g r,o,a})

/-- Generate by pairs of supported tests having linked pure matches. The two
coordinates of an individual generator need not be related by descent. -/
def ArthurSpan : Submodule ℂ p.TestPair :=
  Submodule.span ℂ {v | ∃ (f : (B.group x).IdentityTest) (h : (B.group p.residual).IdentityTest),
    v = (f.val,h.val) ∧ v ∈ p.ArthurPairs.{u,v,w,i,g,r,o,a,l} D}

variable {p D}

theorem UnmarkedPair.span_le (hp : p.UnmarkedPair) :
    p.ArthurSpan.{u,v,w,i,g,r,o,a,l} D ≤ Submodule.span ℂ (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D) := by
  apply Submodule.span_le.mpr
  rintro v ⟨f,h,rfl,hm⟩
  exact Submodule.subset_span (hp.origin (f := f) (g := h) hm)

namespace OriginChart
variable {T : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    {C : p.OriginChart T P}

theorem spanned_of_cosetSums (hp : p.UnmarkedPair)
    (hs : (B.group x).OnCosets (C.graph ⁻¹' ↑(p.ArthurSpan.{u,v,w,i,g,r,o,a,l} D))) :
    C.Spanned.{u,v,w,i,g,r,o,a,l} D := by
  have h := (LocalGroup.onCosets_iff ((p.ArthurSpan.{u,v,w,i,g,r,o,a,l} D).comap C.graph)).mp hs
  exact fun f => hp.span_le (D := D) (h f)

theorem cosetSums_of_pure
    (hs : (B.group x).OnCosets (C.graph ⁻¹' p.ArthurPairs.{u,v,w,i,g,r,o,a,l} D)) :
    (B.group x).OnCosets (C.graph ⁻¹' ↑(p.ArthurSpan.{u,v,w,i,g,r,o,a,l} D)) := by
  intro U hu hc
  obtain ⟨V,hv,hVU,ha⟩ := hs U hu hc
  refine ⟨V,hv,hVU,fun a h => ?_⟩
  let f : (B.group x).IdentityTest := ⟨_,LocalGroup.coset_support hv (hVU.trans hu) h⟩
  exact Submodule.subset_span ⟨f,C.residual f,C.graph_identity f,ha a h⟩

end OriginChart
end ProperInduction

namespace Transfers.Operators
open private product_second from Langlands.Endoscopy.Classification.SpanningInduction
open private nonarch from Langlands.Endoscopy.Classification.ChartInductionProof
variable (R : D.Operators)

/-- Coordinates on the specified induction, with unimodular group and Levi. -/
def MarkedCoordinates (q : B.Presentation x) : Prop :=
  (∀ z : (B.group x).X, modularCharacter z = 1) ∧
  (∀ z : R.linear.Levi q, modularCharacter z = 1) ∧
  ∃ _ : SecondCountableTopology (B.group x).X,
    letI := nonarch (B.group x)
    ∃ dy : Measure (R.linear.Levi q), Nonempty ((R.model q).Coordinates dy)

/-- Coordinates on a parabolic with coset tests on the graph of descent.
Second countability of the Levi factors follows from that of the group. -/
def CosetModel (q : B.ProperInduction x) : Prop :=
  (∀ z : (B.group x).X, modularCharacter z = 1) ∧
  (∀ z : q.Levi R.linear, modularCharacter z = 1) ∧
  ∃ _ : SecondCountableTopology (B.group x).X,
    letI := nonarch (B.group x)
    ∃ (P : ParabolicModel (B.group x).X (q.Levi R.linear)) (M : q.OriginChart R.linear P),
      letI := (product_second (fun j => R.linear.group (B.C.dim (q.gl j)))
        (B.group q.residual) P).2
      (B.group x).OnCosets (M.graph ⁻¹' ↑(q.ArthurSpan.{u,v,w,i,g,r,o,a,l} D))

variable {R}

theorem MarkedCoordinates.normalized {q : B.Presentation x} (h : R.MarkedCoordinates q) :
    (R.model q).Normalized (B.group x) := by
  obtain ⟨hg,hl,sc,dy,⟨C⟩⟩ := h
  let := nonarch (B.group x)
  exact C.normalized hg hl

theorem CosetModel.spanning {q : B.ProperInduction x} (h : R.CosetModel.{u,v,w,i,g,r,o,a,l} q)
    (hq : q.UnmarkedPair) : R.SpanningModel.{u,v,w,i,g,r,o,a,l} q := by
  obtain ⟨hg,hl,sc,P,M,hm⟩ := h
  let := nonarch (B.group x)
  let := (product_second (fun j => R.linear.group (B.C.dim (q.gl j))) (B.group q.residual) P).2
  exact ⟨inferInstance,sc,P,M,M.coords.normalized hg hl,
    ProperInduction.OriginChart.spanned_of_cosetSums (C := M) hq hm⟩

end Transfers.Operators
end PacketTable

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}

/-- One catalogue supplies strings on the mixed locus and chooses the pairs
for the parabolic calculation. Only an unmarked pair uses ordinary traces. -/
theorem WordDegree.of_cosets
    (cat : L.row.InductionCatalog.{u,v,w,i,max (u+1) r,o,a} F G.extension)
    (mixed : L.PureRange C G → (∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G →
      ∀ φ, L.WordPacket H φ) → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ →
        ((L.table G.extension).DistinctGood (G.key ψ) ∧ L.WholeTests G ψ) ∨
        ∃ f, PacketTable.Transfers.Operators.WordTests.{u,v,w,i,u,max (u+1) r,o,a}
          (L.row.ops G.extension) (G.key ψ) f)
    (marked : L.PureRange C G → (∀ ψ, L.WordPacket G ψ) → ∀ ψ, G.CoTempered ψ →
      ¬ G.Tempered ψ → ∀ q : (L.table G.extension).Presentation (G.key ψ), q.t = 1 →
        (L.row.ops G.extension).MarkedCoordinates.{u,v,w,i,u,max (u+1) r,o,a} q)
    (other : L.PureRange C G → (∀ ψ, L.WordPacket G ψ) → ∀ ψ, ¬ G.Tempered ψ →
      ¬ (L.table G.extension).DistinctGood (G.key ψ) →
      ¬ (L.table G.extension).RepeatedSelfDual (G.key ψ) →
      ∀ q : (L.table G.extension).ProperInduction (G.key ψ), q.UnmarkedPair →
        ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r} ∧
          (L.row.ops G.extension).CosetModel.{u,v,w,i,u,max (u+1) r,o,a,l} q) :
    L.WordDegree.{u,v,w,i,r,o,a,l} F C G := by
  constructor
  · intro pure below ψ ht hc
    rcases mixed pure below ψ ht hc with h | h
    · exact .inl h
    exact .inr ⟨(InductionCatalog.consequences F L.row cat).1,h⟩
  intro pure packet ψ
  apply ParabolicAt.of_catalog
  intro ht hd _
  refine ⟨cat,fun hc q hq => (marked pure packet ψ hc ht q hq).normalized,?_⟩
  intro hn q hq
  obtain ⟨ord,model⟩ := other pure packet ψ ht hd hn q hq
  exact .inr ⟨ord,model.spanning hq⟩

end LocalSystem
end Langlands.Endoscopy.Classification
