import Langlands.Endoscopy.Classification.LocalPrincipalStrict
import Langlands.Endoscopy.Classification.LocalPrincipalTranslatedFactors

/-! # Rational class coverage for the principal Jacquet comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

/-- Membership of a rational class in a set up to twisted conjugation. -/
def Orbit.Intersects (x : Orbit G θ) (S : Set G.X) : Prop :=
  ∃ t, (TwistedSpace.ofAut θ).conj t x.point ∈ S

/-- Each rational class meeting `S` occurs at most once. -/
def DistinctOn {I : Type*} (x : I → Orbit G θ) (S : Set G.X) : Prop :=
  ∀ i j, (x i).Intersects S → (TwistedSpace.ofAut θ).IsConjugate ⊤
    (x i).point (x j).point → i = j

/-- Strict contraction, rational class coverage and the centralizer and
normalization data for classes meeting a single Levi coset. -/
def Descent.ClassCover (P : Descent G θ M τ) (K : OpenSubgroup G.X) (z h : M.X)
    {I : Type*} {T : Type*} (x : I → Orbit G θ) (y : T → Orbit M τ)
    (rel : I → T → Prop) : Prop :=
  let S := {m : M.X | m * h⁻¹ ∈ P.level K}
  let f := fun m => P.chart.i (z * m)
  P.StrictAt K (z * h) ∧ DistinctOn x (f '' S) ∧ DistinctOn y S ∧
    (∀ j, (y j).Intersects S → ∃ i, rel i j ∧ P.Corresponds z h (x i) (y j)) ∧
    (∀ i, ∀ m ∈ S, (TwistedSpace.ofAut θ).IsConjugate ⊤ (x i).point (f m) →
      ∃ j, (TwistedSpace.ofAut τ).IsConjugate ⊤ (y j).point m)
end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

/-- The contracting level in the ambient coordinates of the principal row. -/
def CutLevi.Level.ambient {s : Cuts x.G.degree} {P : Y.CutLevi s}
    {φ : SchwartzBruhat P.M.X} (C : P.Level φ) : OpenSubgroup (D.gl x).glGroup.X :=
  letI := H.topology
  OpenSubgroup.comap Y.target.symm.toMonoidHom Y.target.symm.continuous C.data.K

/-- Class coverage and central factor data on deep rays of the principal system. -/
def PrincipalData.ClassDescent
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
          (∀ b j, R.TranslatedFactors E.Carrier (L b j).val (ι b j)
            C.a (C' b).a (χ b.val) n) ∧
          (∀ h, φ h ≠ 0 →
            (A.cut s hs).data.ClassCover C.ambient (C.a.val ^ n) h
              (fun t : ↥R.source => t.val)
              (fun q : Σ b, Σ j, ↥(L b j).val.source => q.2.2.val)
              (fun t q => ι q.1 q.2.1 q.2.2 = t)) ∧
          (∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
            (A.descent (project x.G s b.val)).data.ClassCover (C' b).data.K
              ((C' b).a.val ^ n) h (fun t : ↥R.target => t.val)
              (fun q : Σ j, ↥(L b j).val.target => q.2.val) (fun _ _ => True))

def PrincipalClassesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), Function.Involutive (D.gl x).twist →
      SecondCountableTopology (connected (B.group x)).X → A.ClassDescent → A.CosetTransport

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
