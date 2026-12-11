import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalChamberFace
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantSpectrum

/-! # The extremal split-character quotient of ordinary coinvariants -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.GKModule

universe u v w x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R) {P₀ P : ParabolicPair R}

/-- An exponent restricts to a scalar quotient on every standard face. -/
theorem restrictExponent_mem_splitCoinvariantExponents (hMin : P₀.IsMinimal)
    (hFace : P₀.StandardFace P) {ν : P₀.ComplexDual}
    (hν : ν ∈ X.splitCoinvariantExponents P₀) :
    hFace.restrictExponent ν ∈ X.splitCoinvariantExponents P := by
  obtain ⟨p, hpSurj, hp, _⟩ := X.parabolicCoinvariantsInStages P₀ P hMin hFace
  let U := X.nilradicalPower P 1
  let D := X.splitCharacterRelations P₀ ν
  let f := D.mkQ.comp p
  have hSurj : Function.Surjective f := (Submodule.mkQ_surjective D).comp hpSurj
  have hNonzero : f ≠ 0 := by
    have : Nontrivial (X.splitCharacterQuotient P₀ ν) :=
      Submodule.Quotient.nontrivial_iff.mpr hν
    intro h
    obtain ⟨y, hy⟩ := exists_ne (0 : X.splitCharacterQuotient P₀ ν)
    obtain ⟨q, hq⟩ := hSurj y
    rw [h, LinearMap.zero_apply] at hq
    exact hy hq.symm
  refine X.mem_splitCoinvariantExponents_of_map P (hFace.restrictExponent ν)
    hNonzero fun A q => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective U q
  have hSplit : p (X.nilradicalQuotientSplit P A (U.mkQ a)) =
      X.nilradicalQuotientSplit P₀ (hFace.inclusion A) (p (U.mkQ a)) := by
    rw [hp]
    exact hp _
  have hRho : P₀.rho (hFace.inclusion A) = P.rho A := by
    have hZero : P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le (hFace.inclusion A) = 0 := by
      apply Subtype.ext
      change (A : 𝔸) - P.splitProj A = 0
      rw [P.splitProj_of_mem A.prop, sub_self]
    rw [hFace.rhoInStages hMin, hFace.splitProjection_inclusion, hZero, map_zero, add_zero]
  change D.mkQ (p (X.nilradicalQuotientSplit P A (U.mkQ a))) =
    (ν (hFace.inclusion A) + (P.rho A : ℂ)) • D.mkQ (p (U.mkQ a))
  rw [hSplit, X.splitCharacterQuotient_scalar P₀ ν, hRho]

/-- Exponents of a zero Levi quotient combine with the prescribed split
character to give exponents of the original minimal coinvariants. -/
theorem joinExponents_mem_splitCoinvariantExponents_of_surjective (hMin : P₀.IsMinimal)
    (hFace : P₀.StandardFace P) (Y : GKModule.{u, v, x} P.zeroLevi)
    (ν : P.ComplexDual)
    (S : (X.Space ⧸ X.nilradicalPower P 1) →ₗ[ℂ] Y.Space) (hSurj : Function.Surjective S)
    (hLie : ∀ Z : P.zeroLevi.lieAlgebra, ∀ q,
      S (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] Z) q) =
        Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) (S q))
    (hSplit : ∀ H q, S (X.nilradicalQuotientSplit P H q) = (ν H + (P.rho H : ℂ)) • S q)
    (μ : (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le).ComplexDual)
    (hμ : μ ∈ Y.splitCoinvariantExponents (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le)) :
    hFace.joinExponents hMin ν μ ∈ X.splitCoinvariantExponents P₀ := by
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  let U := X.nilradicalPower P 1
  let V := X.nilradicalPower P₀ 1
  let N := Y.nilradicalPower L 1
  let D := Y.splitCharacterRelations L μ
  let W := Y.splitCharacterQuotient L μ
  let A : (X.Space ⧸ U) →ₗ[ℂ] W := D.mkQ.comp (N.mkQ.comp S)
  have hNil (Z : P.zeroLevi.lieAlgebra) (hZ : (Z : 𝔸) ∈ L.nilradical) (q : X.Space ⧸ U) :
      A (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] Z) q) = 0 := by
    have hMk : N.mkQ (Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) (S q)) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr
        (Y.lieAction_mem_nilradicalPower_one L (L.one_tmul_mem_complexNilradical hZ) (S q))
    change D.mkQ (N.mkQ (S (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] Z) q))) = 0
    rw [hLie, hMk, map_zero]
  have hWeightP (H : P.splitPart) (q : X.Space ⧸ U) :
      A (X.nilradicalQuotientSplit P H q) = (ν H + (P.rho H : ℂ)) • A q := by
    change D.mkQ (N.mkQ (S (X.nilradicalQuotientSplit P H q))) = _
    rw [hSplit, map_smul, map_smul]
    rfl
  have hWeightL (B : L.splitPart) (q : X.Space ⧸ U) :
      A (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) q) =
        (μ B + (L.rho B : ℂ)) • A q := by
    change D.mkQ (N.mkQ (S
      (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) q))) = _
    rw [hLie]
    exact Y.splitCharacterQuotient_scalar L μ B (N.mkQ (S q))
  obtain ⟨f, hf, hWeight⟩ :=
    (X.splitCoinvariantCharactersInStages W P₀ P hMin hFace ν μ A).mpr ⟨hNil, hWeightP, hWeightL⟩
  refine X.mem_splitCoinvariantExponents_of_map P₀ _ (f := f) ?_ hWeight
  have : Nontrivial W := Submodule.Quotient.nontrivial_iff.mpr hμ
  intro hZero
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨q, hq⟩ := ((Submodule.mkQ_surjective D).comp
    ((Submodule.mkQ_surjective N).comp hSurj)) y
  change A q = y at hq
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective U q
  rw [← hf, hZero, LinearMap.zero_apply] at hq
  exact hy hq.symm

/-- The extremal face provides a nonzero scalar quotient of parabolic
coinvariants and controls all exponents of zero Levi quotients. -/
def ExtremalSplitCoinvariantsStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hMin : P₀.IsMinimal),
    FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P₀ 1) →
    X.nilradicalPower P₀ 1 ≠ ⊤ →
    ∃ (H : P₀.splitPart) (hH : H ∈ P₀.closedPositiveChamber),
      let P := P₀.chamberPointParabolic hMin H
      let hFace := P₀.chamberPointStandardFace hMin hH
      let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
      ∃ ν : P.ComplexDual, ν ∈ X.splitCoinvariantExponents P ∧
        (∀ A : P.splitPart, (ν A).re = -traceForm (H : 𝔸) (A : 𝔸)) ∧
        ∀ (μ : L.ComplexDual), hFace.joinExponents hMin ν μ ∈ X.splitCoinvariantExponents P₀ →
          ∀ B ∈ L.closedPositiveChamber, 0 ≤ (μ B).re

theorem extremalSplitCoinvariants : X.ExtremalSplitCoinvariantsStatement := by
  intro P₀ hMin hFin hN
  classical
  obtain ⟨hFinite, hNonempty⟩ := X.splitCoinvariantSpectrum P₀ hFin
  have hMem (ν : P₀.ComplexDual) :
      ν ∈ hFinite.toFinset ↔ ν ∈ X.splitCoinvariantExponents P₀ := Set.Finite.mem_toFinset hFinite
  obtain ⟨ν, hν, H, hH, hTrace, hNonneg⟩ :=
    P₀.extremalChamberFace hMin hFinite.toFinset
      (by obtain ⟨ξ, hξ⟩ := hNonempty hMin hN; exact ⟨ξ, (hMem ξ).mpr hξ⟩)
  let hFace := P₀.chamberPointStandardFace hMin hH
  refine ⟨H, hH, hFace.restrictExponent ν,
    X.restrictExponent_mem_splitCoinvariantExponents hMin hFace ((hMem ν).mp hν),
    hTrace, fun μ hμ => hNonneg μ ((hMem _).mpr hμ)⟩

end Langlands.RealReductive.GKModule
