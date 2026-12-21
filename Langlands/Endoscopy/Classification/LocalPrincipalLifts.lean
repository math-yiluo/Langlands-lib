import Langlands.Endoscopy.Classification.LocalPrincipalJacquet
import Langlands.Representation.Jacquet.DeepTranslate

/-! # The geometric condition on central translates for principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts.Ordinary
variable {L : LocalGroup.{g}} (P : Ordinary.{g,r} L)

/-- The inverse half modulus on the actual ordinary Levi. -/
def weight : P.levi.X →* ℂ :=
  letI := P.na
  (Units.coeHom ℂ).comp
    (HaarModulus.closedInverseHalfCharacter P.U P.closed P.M P.h.levi_le_normalizer)

structure Level (f : SchwartzBruhat P.levi.X) where
  a : Subgroup.center P.levi.X
  data : Jacquet.DeepLevel (H := P.levi.X) (G := (connected L).X)
    (show P.levi.X →* (connected L).X from P.M.subtype) P.U P.weight a f

def Level.lift {P : Ordinary.{g,r} L} {f : SchwartzBruhat P.levi.X} (C : P.Level f)
    (n : ℕ) : SchwartzBruhat (connected L).X :=
  letI := P.na
  letI : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  C.data.lift (G := (connected L).X) (H := P.levi.X) (connected L).haar P.levi.haar n
end PrincipalCuts.Ordinary

namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

namespace CutLevi
variable {s : Cuts x.G.degree} (P : Y.CutLevi s)

/-- The inverse half modulus pulled back by the Levi chart. -/
def weight : P.M.X →* ℂ :=
  letI := H.topology
  (Units.coeHom ℂ).comp
    ((H.leviHalfModulus (Aubert.ActualCutComplex.shape s))⁻¹.comp P.e.toMonoidHom)

structure Level (φ : SchwartzBruhat P.M.X) where
  [na : NonarchimedeanGroup P.M.X]
  a : Subgroup.center P.M.X
  data : letI := H.topology
         Jacquet.DeepLevel
           (((Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier).comp P.e.toMonoidHom)
           ((Aubert.ActualCutComplex.shape s).unipotentSubgroup E.Carrier) P.weight a φ

/-- The ambient lift in the coordinates and measure of the principal twisted test. -/
def Level.lift {P : Y.CutLevi s} {φ : SchwartzBruhat P.M.X} (C : P.Level φ)
    (n : ℕ) : SchwartzBruhat (D.gl x).glGroup.X :=
  letI := H.topology
  letI := H.generalLinearNonarchimedean x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  letI := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  letI := C.na
  Hecke.TestFunction.pullback Y.target.symm.toHomeomorph
    (C.data.lift ((D.gl x).glGroup.haar.map Y.target.symm) P.M.haar n)
end CutLevi

/-- Eventual matching on the ambient rows, for explicit compact averages of
translated Levi tests. The level on each side is fixed along its ray. -/
def PrincipalData.DeepMatching
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    (∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b, R.Matches φ (ψ b)) →
    ∃ (C : (A.cut s hs).Level φ)
      (C' : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ),
      ∀ᶠ n : ℕ in atTop, ∀ R ∈ A.rows, R.Matches (C.lift n)
        (∑ b : ↥(weyl x.G s), ((χ b.val : ℂ) ^ n) • (C' b).lift n)

def DeepLiftsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), A.Presents → A.DeepMatching → A.DeepLifts

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
