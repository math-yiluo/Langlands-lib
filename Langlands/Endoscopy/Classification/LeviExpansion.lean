import Langlands.Endoscopy.Classification.LeviCharacter
import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # The Jacquet character expansion on the selected component -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical
universe u v w i g r o

namespace LocalGroup

/-- One family of parabolics for a given component of the full group. -/
structure Cuts (L : LocalGroup.{g}) (H : OpenSubgroup L.X) (P : Type) where
  cut : P → Cut L H
  rank : P → ℕ
  admissible : ∀ p (π : L.Irr.{g,r}), IsAdmissible ((cut p).jacquet π).representation
  induced : ∀ p (π : L.Irr.{g,r}),
    IsAdmissible ((cut p).induce ((cut p).jacquet π)).representation

namespace Cuts
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {P : Type}
    (C : Cuts.{g,r} L H P)

/-- Jacquet distribution of a finite combination of labels. -/
def levi (p : P) : (L.Irr.{g,r} →₀ ℂ) →ₗ[ℂ] Distribution (C.cut p).M :=
  Finsupp.linearCombination ℂ fun π =>
    (C.cut p).leviTrace ((C.cut p).jacquet π) (C.admissible p π)

/-- Distribution of the signed sum of induced Jacquet modules. -/
def alternating [Fintype P] (π : L.Irr.{g,r}) : Distribution L.X :=
  ∑ p, (-1 : ℂ) ^ C.rank p •
    (C.cut p).inducedTrace ((C.cut p).jacquet π) (C.induced p π)

/-- Value of that sum after applying the character formula term by term. -/
def expansion [Fintype P] (v : L.Irr.{g,r} →₀ ℂ) (f : SchwartzBruhat L.X) : ℂ :=
  ∑ p, (-1 : ℂ) ^ C.rank p * C.levi p v ((C.cut p).constant f)

end Cuts
end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Use the full orthogonal group precisely for an outer representative. -/
def acting (x : Key K) (s : A (B.P x).I) : OpenSubgroup (B.group x).X :=
  if B.C.kind (B.P x).group = .evenO ∧ s ∉ (B.P x).family.plus then ⊤
    else (B.group x).identity

/-- Component comparison on individual models. Only the selected distribution
is prescribed, and only on the component of the test. -/
def Models.Induction {B : PacketTable.{u,v,w,i,g,r,o} K} (M : B.Models)
    (x : Key K) (s : A (B.P x).I) {P : Type} [Fintype P]
    (C : LocalGroup.Cuts.{g,r} (B.group x) (B.acting x s) P) : Prop :=
  ∀ (π : (B.group x).Irr.{g,r}) (f : B.S.Test (B.P x).group), B.S.Support (B.P x) s f →
    (if B.C.kind (B.P x).group = .evenO ∧ s ∉ (B.P x).family.plus then
      (M (B.P x).group).outer π f else (M (B.P x).group).inner π f) = C.alternating π f

/-- Expand `J.realize` on the prescribed component, including the outer case,
using normalized induction and the actual Jacquet functors. -/
def ComponentExpansionStatement : Prop :=
  LocalGroup.InductionCharacterStatement.{g,r} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (M : B.Models) (J : B.Duality),
    J = B.duality M → ∀ (x : Key K) (s : A (B.P x).I) {P : Type} [Fintype P]
      (C : LocalGroup.Cuts.{g,r} (B.group x) (B.acting x s) P), M.Induction x s C →
      ∀ (v : B.S.Irr (B.P x).group →₀ ℂ) (f : B.S.Test (B.P x).group), B.S.Support (B.P x) s f →
        J.realize (B.P x) s v f = C.expansion v f

end PacketTable
end Langlands.Endoscopy.Classification
