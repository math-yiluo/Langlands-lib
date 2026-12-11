import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalSplitCoinvariants
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKQuotient
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedChamberFace
import Langlands.Representation.RealReductive.LanglandsClassification.ZeroLeviCoinvariantFiniteGeneration

/-! # The zero Levi quotient at an imaginary face -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R)

/-- Nonnegative ordinary minimal exponents give a parabolic coinvariant
quotient with imaginary split character and strict zero Levi exponents. -/
def ImaginaryFaceZeroLeviQuotientStatement : Prop :=
  X.IsIrreducible →
  ∀ (P₀ : ParabolicPair R) (hMin : P₀.IsMinimal),
    FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P₀ 1) →
    X.nilradicalPower P₀ 1 ≠ ⊤ →
    (∀ η ∈ X.splitCoinvariantExponents P₀, ∀ T ∈ P₀.closedPositiveChamber, 0 ≤ (η T).re) →
    ∃ (H : P₀.splitPart) (hH : H ∈ P₀.closedPositiveChamber),
      let P := P₀.chamberPointParabolic hMin H
      let hFace := P₀.chamberPointStandardFace hMin hH
      let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
      ∃ (ν : P.ComplexDual) (Y : GKModule.{u, v, w} P.zeroLevi)
          (S : (X.Space ⧸ X.nilradicalPower P 1) →ₗ[ℂ] Y.Space),
        (∀ A : P.splitPart, (ν A).re = 0) ∧
        Y.IsIrreducible ∧ Function.Surjective S ∧
        (X.zeroLeviCoinvariantModule P).IsIntertwiner Y S ∧
        (∀ A q, S (X.nilradicalQuotientSplit P A q) = (ν A + (P.rho A : ℂ)) • S q) ∧
        ∀ μ ∈ Y.splitCoinvariantExponents L, ∀ B ∈ L.closedPositiveChamber,
          B ≠ 0 → 0 < (μ B).re

theorem imaginaryFaceZeroLeviQuotient : X.ImaginaryFaceZeroLeviQuotientStatement := by
  intro hX P₀ hMin hFin hProper hNonneg
  have hNonempty := (X.splitCoinvariantSpectrum P₀ hFin).2 hMin hProper
  obtain ⟨η, hη, H, hH, hImaginary, hStrict⟩ :=
    P₀.temperedChamberFace hMin (X.splitCoinvariantExponents P₀) hNonempty hNonneg
  let P := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let ν := hFace.restrictExponent η
  have hν := X.restrictExponent_mem_splitCoinvariantExponents hMin hFace hη
  let D := X.splitCharacterRelations P ν
  let Q := X.splitCharacterCoinvariantModule P ν
  have hQ : Nontrivial Q.Space := Submodule.Quotient.nontrivial_iff.mpr hν
  obtain ⟨Y, f, hY, hf, hfSurj⟩ :=
    Q.irreducibleGKQuotient hQ (X.splitCharacterCoinvariantFiniteGeneration P hX ν)
  let S := f.comp D.mkQ
  have hSurj : Function.Surjective S := hfSurj.comp D.mkQ_surjective
  have hD := X.isIntertwiner_splitCharacterCoinvariantModule_mkQ P ν
  have hS : (X.zeroLeviCoinvariantModule P).IsIntertwiner Y S := by
    constructor
    · intro k q
      exact (congrArg f (hD.1 k q)).trans (hf.1 k (D.mkQ q))
    · intro Z q
      exact (congrArg f (hD.2 Z q)).trans (hf.2 Z (D.mkQ q))
  have hSplit (A : P.splitPart) (q : X.Space ⧸ X.nilradicalPower P 1) :
      S (X.nilradicalQuotientSplit P A q) = (ν A + (P.rho A : ℂ)) • S q := by
    calc
      S (X.nilradicalQuotientSplit P A q) = f ((ν A + (P.rho A : ℂ)) • D.mkQ q) :=
        congrArg (fun z : X.splitCharacterQuotient P ν => f z)
          (X.splitCharacterQuotient_scalar P ν A q)
      _ = (ν A + (P.rho A : ℂ)) • S q := f.map_smul _ _
  refine ⟨H, hH, ν, Y, S, hImaginary, hY, hSurj, hS, hSplit, ?_⟩
  intro μ hμ
  exact hStrict μ (X.joinExponents_mem_splitCoinvariantExponents_of_surjective hMin hFace
    Y ν S hSurj (fun Z q => hS.2 ((1 : ℂ) ⊗ₜ[ℝ] Z) q) hSplit μ hμ)

end Langlands.RealReductive.GKModule
