import Langlands.BaseChange.WeylIntegrationData
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.LocalCharacter
import Mathlib.RepresentationTheory.Irreducible

/-! # Compact discriminant bound for irreducible admissible characters of `GL_n`

Harish-Chandra's local boundedness of `|D_G|^{1/2} Θ_π` (Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, 1999, Theorem 16.3), stated for `GL_n` over a
nonarchimedean local field of characteristic zero as a bound on each compact set.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- For an irreducible admissible representation `ρ` of `GL_n(F)` and a compact set
`K ⊆ GL_n(F)`, the function `|D|^{1/2} |Θ_ρ|` is bounded on the regular semisimple points of `K`:
there is a constant `C` with `‖c‖ |D(g)|^{1/2} ≤ C` for every regular semisimple `g ∈ K` and every
character value `c` of `ρ` at `g`. Here `D` is the Weyl discriminant and `|·|` the normalized
absolute value of `F`. This is the local boundedness clause of Harish-Chandra's Theorem 16.3,
specialized to `GL_n`. -/
def CompactCharacterDiscriminantBoundStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible →
      ∀ K : Set (GeneralLinear n F), IsCompact K →
        ∃ C : ℝ, ∀ g ∈ K, ∀ c : ℂ, IsRegularSemisimple g →
          HasCharacterValue ρ hρ g c →
            ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤ C

end Langlands.BaseChange
