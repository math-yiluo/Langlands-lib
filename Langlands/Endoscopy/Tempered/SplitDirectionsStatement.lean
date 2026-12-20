import Langlands.Endoscopy.Tempered.SplitRegularStatement
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement
import Langlands.Group.GL.LowerBlockLocalizationCoordinates
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Opposite factors and the pinned character in exponential coordinates -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace GeneralLinear HarmonicAnalysis Tempered

/-- The opposite Borel in the split matrix presentation. -/
def oppositeBorel (b : Family) (n : ℕ) (F : Type) [Field F] : Subgroup (points b n F) :=
  (lowerTriangularSubgroup _ F).comap (points b n F).subtype

/-- The square scaling on successive subdiagonals, including the inverse
square scaling on the first superdiagonal. -/
def PrincipalAction {b : Family} {n : ℕ} {F : Type} [Field F]
    (a : Fˣ →* points b n F) : Prop :=
  ∀ t, a t ∈ torus b n F ∧ ∀ (M : Mat b n F) i j,
    ((a t).val.val * M * ((a t).val⁻¹).val) i j =
      ((t ^ (2 * i.val) / t ^ (2 * j.val) : Fˣ) : F) * M i j

/-- A principal torus action, the opposite nilpotent and the phase identities
for both factors on a common neighborhood, uniformly in the torus parameter. -/
def SplitDirectionsStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F)), 0 ∈ e.source →
    (∀ M ∈ e.source, (e M).val.val = exp M.val) →
    let U := unipotent b n F
    let P := oppositeBorel b n F
    let χ := whittaker b n ψ.complex
    IsClosed (U : Set (points b n F)) ∧ IsClosed (P : Set (points b n F)) ∧
    IsLocallyConstant χ ∧
    ∃ (X : lieSpace b n F) (c : Fin n → F) (a : Fˣ →* points b n F),
      (∀ i, c i ≠ 0) ∧ X.val = ∑ i : Fin n, c i • negativeSimple b F i ∧
      (∃ g : points b n F, g ∈ torus b n F ∧
        X.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) ∧
      PrincipalAction a ∧
      ∀ᶠ M in 𝓝 (0 : lieSpace b n F), ∀ t : Fˣ,
        let z := a t * e M * (a t)⁻¹
        let α := inversePhase ψ (lieTrace b n F) X t
        (z ∈ U ↔ ∀ i j, j ≤ i → M.val i j = 0) ∧
        (z ∈ P ↔ ∀ i j, i < j → M.val i j = 0) ∧
        (∀ u : U, z = u.val → (χ u)⁻¹ = α M) ∧ (z ∈ P → α M = 1)

end Langlands.Endoscopy.SplitBC
