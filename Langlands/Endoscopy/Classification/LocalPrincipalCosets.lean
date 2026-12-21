import Langlands.Endoscopy.Classification.LocalPrincipalLifts
import Langlands.Representation.Jacquet.DeepCosets

/-! # Orbital volumes on deep cosets for principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts.Ordinary.Level
variable {L : LocalGroup.{g}} {P : Ordinary.{g,r} L} {f : SchwartzBruhat P.levi.X}
    (C : P.Level f)

def preimage : OpenSubgroup P.levi.X :=
  C.data.preimage (G := (connected L).X) (H := P.levi.X)

def base (hc : IsCompact (C.preimage : Set P.levi.X)) (h : P.levi.X) :
    SchwartzBruhat P.levi.X :=
  letI := P.na
  letI : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  Jacquet.DeepLevel.coset P.levi.haar C.preimage hc h

def image (n : ℕ) (h : P.levi.X) : SchwartzBruhat (connected L).X :=
  letI := P.na
  C.data.imageCoset (G := (connected L).X) (H := P.levi.X) (connected L).haar n h
end PrincipalCuts.Ordinary.Level

namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

namespace CutLevi.Level
variable {s : Cuts x.G.degree} {P : Y.CutLevi s} {φ : SchwartzBruhat P.M.X} (C : P.Level φ)

def preimage : OpenSubgroup P.M.X :=
  letI := H.topology
  C.data.preimage

def base (hc : IsCompact (C.preimage : Set P.M.X)) (h : P.M.X) : SchwartzBruhat P.M.X :=
  letI := C.na
  Jacquet.DeepLevel.coset P.M.haar C.preimage hc h

def image (n : ℕ) (h : P.M.X) : SchwartzBruhat (D.gl x).glGroup.X :=
  letI := H.topology
  letI := H.generalLinearNonarchimedean x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  Hecke.TestFunction.pullback Y.target.symm.toHomeomorph
    (C.data.imageCoset ((D.gl x).glGroup.haar.map Y.target.symm) n h)
end CutLevi.Level

/-- Descent of the normalized orbital volumes of single cosets, with a separate
central character law for the factors on each contributing Levi row. -/
def PrincipalData.CosetDescent
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    ∃ (C : (A.cut s hs).Level φ)
      (C' : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ) (hc : IsCompact (C.preimage : Set (A.cut s hs).M.X))
      (hc' : ∀ b, IsCompact ((C' b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X)),
      ∀ᶠ n : ℕ in atTop, ∀ R ∈ A.rows,
        ∃ (k : ↥(weyl x.G s) → ℕ)
          (L : ∀ b : ↥(weyl x.G s), Fin (k b) → ↥(A.levis s hs b.val))
          (ι : ∀ b j, ↥(L b j).val.source → ↥R.source),
          (∀ b j y, R.factor (ι b j y).val = χ b.val ^ n * (L b j).val.factor y.val) ∧
          (∀ h, φ h ≠ 0 → ∀ t : ↥R.source,
            t.val.value (C.image n h) =
              ∑ b, ∑ j, ∑ y : ↥(L b j).val.source,
                if ι b j y = t then y.val.value (C.base hc h) else 0) ∧
          (∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
            (∑ t ∈ R.target, t.value ((C' b).image n h)) =
              ∑ j, ∑ y ∈ (L b j).val.target, y.value ((C' b).base (hc' b) h))

def PrincipalCosetsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), A.CosetDescent → A.DeepMatching

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
