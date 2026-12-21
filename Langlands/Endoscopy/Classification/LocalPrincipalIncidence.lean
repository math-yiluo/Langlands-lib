import Langlands.Endoscopy.Classification.LocalPrincipalFamily
import Langlands.Endoscopy.Classification.LocalPrincipalChamber
import Langlands.Endoscopy.Classification.AubertRepresentatives

/-! # Incidence of matching classes with contracting Levi chambers -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- The rational classes in the row detect a single relevant chamber label
or are disjoint from all the chambers on both sides. -/
def Row.Incidence {I : Type*} (R : Row G H θ) (S : Set G.X) (T : I → Set H.X) : Prop :=
  ∃ j : Option I, (∀ x ∈ R.source, x.Intersects S ↔ j ≠ none) ∧
    ∀ i, ∀ y ∈ R.target, y.Intersects (T i) ↔ j = some i

/-- The translates of all the indicated cosets lie in one chamber, with
strict levels at their centers and constant half modulus on each coset. -/
def Descent.OnRay (P : Descent G θ M τ) (K : OpenSubgroup G.X) (φ : SchwartzBruhat M.X)
    (z : M.X) (C : Set M.X) : Prop :=
  P.Chamber C ∧ ∀ h, φ h ≠ 0 → P.StrictAt K (z * h) ∧
    ∀ m, m * h⁻¹ ∈ P.level K → z * m ∈ C ∧ P.chart.root (z * m) = P.chart.root (z * h)

/-- When representatives are in these chambers, the ambient row varies
along a central family realizing the indicated translations and scalar. -/
def Deforms (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (rows : Set (Row G H θ)) (C : Set M.X) (D : Set N.X)
    (z : Subgroup.center M.X) (w : Subgroup.center N.X) (c : ℂˣ) : Prop :=
  ∀ R ∈ rows, (∀ x ∈ R.source, x.point ∈ P.chart.i '' C) →
    (∀ y ∈ R.target, y.point ∈ Q.chart.i '' D) →
    ∃ (a : Fˣ →ₜ* Subgroup.center M.X) (b : Fˣ →ₜ* Subgroup.center N.X)
      (χ : Fˣ →* ℂˣ) (t : Fˣ), a t = z ∧ b t = w ∧ χ t = c ∧
        R.CentralFamily P Q rows a b χ t
end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

/-- Chamber conditions for the two systems of charts along central rays. -/
def PrincipalData.Chambers
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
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
          (∀ b, Deforms E.Carrier P (Q b) A.rows S (T b) (C.a ^ n) ((V b).a ^ n) (χ b.val ^ n))

/-- Recover normalized descent on the original Levi rows from chamber
incidence, central families and saturation under change of representatives. -/
def PrincipalIncidenceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData), Function.Involutive (D.gl x).twist →
      SecondCountableTopology (connected (B.group x)).X → Replete A.rows → A.Chambers →
      (Y.ofRows A.ordinary A.descent A.cut A.rows).CosetDescent

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
