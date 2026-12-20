import Langlands.Endoscopy.Weighted.RootWeight
import Langlands.Endoscopy.Weighted.BasisRestriction
import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # Intermediate Levi terms of the modified chamber weight -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily BasisRestriction LogGerm LocalField

universe u r

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω I : Type} [Fintype Ω] [Fintype I]
  {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Real displacement in the symmetric logarithmic convention. -/
def parameters (χ : Ω → I → ℤ) (c : Ω → ℝ) (b : Torus F I) (i : Ω) : ℝ :=
  c i * Real.log (residueNormalizedAbsoluteValue F
    ((eval (χ i) b : F) - (eval (χ i) b : F)⁻¹))

/-- The relative space for a Levi with center `L` above the original center `a`. -/
def normal (a L : Submodule ℝ E) := a ⊓ Lᗮ

/-- Each selection of roots spans the normal space of exactly one intermediate Levi. -/
def NormalSpanStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (Ω : Type) (α : Ω → E), (∀ i, α i ∈ R) → ∀ s : Finset Ω,
      ∃! L : leviSpaces R a, normal a L.val = Submodule.span ℝ (directions a α '' (s : Set Ω))

/-- All intermediate weights are computed using the projections of the
same heights. The diagonal term uses the basis of the zero space. -/
def SignedLeviStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H : Finset E → a), IsPositiveOrthogonalSet R a (-H) →
    ∀ (G : ∀ L : leviSpaces R a, Finset E → L.val),
    (∀ L, IsPositiveOrthogonalSet R L.val (-(G L)) ∧ HeightsUnder R R L.val a (G L) H) →
    ∀ (Ω I : Type) [Fintype Ω] [Fintype I] (α : Ω → E), (∀ i, α i ∈ R) →
    ∀ (χ : Ω → I → ℤ) (c : Ω → ℝ) (S : Finset (I → ℤ))
      (h : ∀ L : leviSpaces R a, ∀ s : Index (normal a L.val) (finrank ℝ (normal a L.val))
        (directions a α), Permitted S (χ ∘ enumerate s))
      (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (b : Torus F I),
      twistedWeight R a (modified a H α (parameters χ c b)) =
        ∑ L : leviSpaces R a, (basisSum (normal a L.val) (directions a α)
          (fun i => c i • directions a α i) χ S (h L)).value b * twistedWeight R L.val (G L)

def LeviWeightStatement : Prop := NormalSpanStatement.{u} ∧ SignedLeviStatement.{u,r}

end Langlands.Endoscopy.Weighted.ChamberWeight
