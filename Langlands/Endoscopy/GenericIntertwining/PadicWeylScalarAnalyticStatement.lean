import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions

/-! # Analytic inputs for the product of normalized p-adic Weyl operators

This is the scalar part of the continuation in AGIKMS v3, §1.7, Proposition 1.7.2.
The normalizing factors use Arthur (2.3.3) and the block exponents of the frame.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization PadicClassical
open scoped Classical

universe u v l g t w

/-- On a full block parameter space the Weyl correction is entire and the
inverse Arthur normalizer has a common analytic denominator for each entry
with finitely many separating root Levi subgroups. -/
def PadicWeylScalarAnalyticStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {k : Kind} {n : ℕ} (L : Levi k n)
    (pair : Weight n → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    {ι : Type t} [Fintype ι] (wt : ι → Lattice n),
    (∀ {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ) (M : Levi k n)
        (S : Splitting F E ψ) (a : Signed n),
      AnalyticOnNhd ℂ (fun s => (arrowAt C L M S pair hc a wt s : ℂ)) Set.univ) ∧
    (∀ {K : Type l} [Field K] {G : Type g} [Group G] [TopologicalSpace G] {η : Type w}
        (std : η → Parabolic G) (U : Frame k n K G) (H : Subgroup G)
        (N : Conventions.{u,v} F E) (Q Q' : LeviParabolic H),
      (separatingLevis std H Q Q').Finite →
      ∃ d b : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ s, d s ≠ 0) ∧
        AnalyticOnNhd ℂ b Set.univ ∧ ∀ s, d s ≠ 0 →
          d s * (normalizingFactor std H N (frameWeightData U L wt pair hc) s Q Q')⁻¹ = b s)

end Langlands.Endoscopy.GenericIntertwining
