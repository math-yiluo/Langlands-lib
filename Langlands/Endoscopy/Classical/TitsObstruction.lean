import Langlands.Endoscopy.Classical.TitsLevi
import Langlands.Endoscopy.Classical.TitsPinning
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement

/-! # The connected Weyl range and the extended Levi in split dimension four -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Four

open EvenOrthogonal (StandardFlag Index position full special standardTorus epsilon sourceMatrix)

universe u

def flag (F : Type u) [Field F] : StandardFlag 1 (1 : Fˣ) :=
  ⟨EvenOrthogonal.SplitFour.lineCut, none⟩

def level : Levi .even 2 := ⟨fun i => if i = 0 then 1 else 0, Signed.identity 2, true⟩

def interchange : Signed 2 := ⟨Equiv.swap 0 1, fun _ => false⟩

def coord (i : Index 1) : Coord .even 2 :=
  ⟨position 1 i, by
    rcases i with (i | i) <;> cases i <;> simp [position, Kind.dim]⟩

def Fails (F : Type u) [Field F] : Prop :=
  let s := flag F
  let ε := epsilon 1 (1 : Fˣ)
  s.connectedM = standardTorus 1 (1 : Fˣ) ∧ ε ∈ s.levi ∧
  ∃ g : full 1 (1 : Fˣ), g ∈ special 1 (1 : Fˣ) ∧
    (∀ i j, sourceMatrix (1 : F) g i j = matrix .even F interchange (coord i) (coord j)) ∧
    g ∈ Subgroup.normalizer (s.connectedM : Set (full 1 (1 : Fˣ))) ∧
    (∀ m ∈ s.connectedM, (g * m) * ε * (g * m)⁻¹ ∉ s.levi) ∧
    g ^ 2 ∈ s.connectedM ∧ (∀ h ∈ s.levi, Commute (g ^ 2) h) ∧ g ^ 4 = 1

/-- The pair interchange represents a connected-Levi Weyl class in split O₄.
No representative of its right coset transports the extended Levi to itself.
Its pinned square is nevertheless central in that Levi. -/
def ObstructionStatement : Prop :=
  level.Standard ∧ level.Relative level interchange ∧ ¬level.FullRelative level interchange ∧
  ∀ (F : Type u) [Field F] [CharZero F], Fails F

end Langlands.Endoscopy.ClassicalTits.Four
