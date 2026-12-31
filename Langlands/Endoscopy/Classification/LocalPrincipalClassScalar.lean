import Langlands.Endoscopy.Classification.LocalPrincipalClasses

/-! # Class descent with scalar transfer factor identities -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter PrincipalCuts
open scoped Classical
universe u v w i g r o a b d

/-- The class comparison after the transfer factors have been evaluated. -/
def PrincipalData.ScalarClasses
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  (D.gl x).glGroup.haar.IsMulRightInvariant ∧
  (connected (B.group x)).haar.IsMulRightInvariant ∧
  (∀ s hs, (A.cut s hs).M.haar.IsMulRightInvariant) ∧
  (∀ q ∈ standard x.G, (A.ordinary q).levi.haar.IsMulRightInvariant) ∧
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    ∃ (C : (A.cut s hs).Level φ)
      (C' : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ),
      IsCompact (C.preimage : Set (A.cut s hs).M.X) ∧
      (∀ b, IsCompact ((C' b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ R ∈ A.rows,
        ∃ (k : ↥(weyl x.G s) → ℕ)
          (L : ∀ b : ↥(weyl x.G s), Fin (k b) → ↥(A.levis s hs b.val))
          (ι : ∀ b j, ↥(L b j).val.source → ↥R.source),
          (∀ b j y, R.factor (ι b j y).val = χ b.val ^ n * (L b j).val.factor y.val) ∧
          (∀ h, φ h ≠ 0 →
            (A.cut s hs).data.ClassCover C.ambient (C.a.val ^ n) h
              (fun t : ↥R.source => t.val)
              (fun q : Σ b, Σ j, ↥(L b j).val.source => q.2.2.val)
              (fun t q => ι q.1 q.2.1 q.2.2 = t)) ∧
          (∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
            (A.descent (project x.G s b.val)).data.ClassCover (C' b).data.K
              ((C' b).a.val ^ n) h (fun t : ↥R.target => t.val)
              (fun q : Σ j, ↥(L b j).val.target => q.2.val) (fun _ _ => True))

theorem PrincipalData.ClassDescent.scalar
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {A : Y.PrincipalData} (ha : A.ClassDescent)
    (ht : TranslatedFactorsStatement.{b,g,g,b,g}) : A.ScalarClasses := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := ha
  refine ⟨h₁,h₂,h₃,h₄,fun s hs φ ψ => ?_⟩
  obtain ⟨C,V,χ,hc,hv,he'⟩ := he s hs φ ψ
  refine ⟨C,V,χ,hc,hv,?_⟩
  filter_upwards [he'] with n hn
  intro R hR
  obtain ⟨k,L,ι,hf,hx,hy⟩ := hn R hR
  exact ⟨k,L,ι,fun b j => ht (hf b j),hx,hy⟩

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
