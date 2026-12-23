import Langlands.Endoscopy.Classification.LocalPrincipalIncidence

/-! # Principal descent over the base field of the norm datum -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex Filter
open scoped Classical
universe u v w i g r o a b d k

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)

/-- Restrict rows using transfer factors over the field of definition of the groups. -/
def ofRowsOver (F : Type k) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ordinary : Label x.G → Ordinary.{g,r} (B.group x))
    (descent : ∀ q, (ordinary q).Constant)
    (cut : ∀ s, reflect s = s → Y.CutLevi s)
    (rows : D.PrincipalRows x) : Y.PrincipalData where
  ordinary := ordinary
  descent := descent
  cut := cut
  rows := rows
  levis s hs t := {R | ∃ S ∈ rows, R.Restricts F (cut s hs).data
    (descent (project x.G s t)).data S}

variable {Y}

/-- The chamber conditions with the parameter of the central family taken in `Fˣ`.
The GL cut and the test functions retain their original coefficient field. -/
def PrincipalData.ChambersOver (A : Y.PrincipalData) (F : Type k) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  (D.gl x).glGroup.haar.IsMulRightInvariant ∧
  (connected (B.group x)).haar.IsMulRightInvariant ∧
  (∀ s hs, (A.cut s hs).M.haar.IsMulRightInvariant ∧ SecondCountableTopology (A.cut s hs).M.X) ∧
  (∀ q ∈ standard x.G, (A.ordinary q).levi.haar.IsMulRightInvariant ∧
    SecondCountableTopology (A.ordinary q).levi.X) ∧
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    ∃ (C : (A.cut s hs).Level φ)
      (V : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ),
      IsCompact (C.preimage : Set (A.cut s hs).M.X) ∧
      (∀ b, IsCompact ((V b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X)) ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (S : Set (A.cut s hs).M.X)
          (T : ∀ b : ↥(weyl x.G s), Set (A.ordinary (project x.G s b.val)).levi.X),
          let P := (A.cut s hs).data
          let Q := fun b : ↥(weyl x.G s) => (A.descent (project x.G s b.val)).data
          P.OnRay C.ambient φ (C.a.val ^ n) S ∧
          (∀ b, (Q b).OnRay (V b).data.K (ψ b.val) ((V b).a.val ^ n) (T b)) ∧
          (∀ R ∈ A.rows, R.Incidence (P.chart.i '' S) (fun b => (Q b).chart.i '' (T b))) ∧
          (∀ b, Deforms F P (Q b) A.rows S (T b) (C.a ^ n) ((V b).a ^ n) (χ b.val ^ n))

/-- If the base field is the matrix field the restricted rows are the original ones. -/
theorem ofRowsOver_eq (A : Y.PrincipalData) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    Y.ofRowsOver E.Carrier A.ordinary A.descent A.cut A.rows =
      Y.ofRows A.ordinary A.descent A.cut A.rows := rfl

/-- The original chamber conditions are the case of equal fields. -/
theorem PrincipalData.chambersOver_iff (A : Y.PrincipalData) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    A.ChambersOver E.Carrier ↔ A.Chambers := Iff.rfl

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
