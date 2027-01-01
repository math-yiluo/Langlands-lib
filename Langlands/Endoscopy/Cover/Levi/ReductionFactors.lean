import Langlands.Endoscopy.Cover.ChiParameter

/-! # Signed coordinates of the Weil cochain -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped Classical

universe u v w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

/-- Evaluate one scalar per opposite pair at the corresponding positive label. -/
def factorPoint (p : D.Gauge) (c : R → ℂˣ) : AnalyticDual (torusAction F K T) :=
  (AnalyticDual.character _).symm <|
    ∏ a ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with a ∈ p.pos,
      tensorPoint (latticePairing _) (c a) (D.label a)

/-- A factor for each index, with inversion for the opposite index. Two successive
changes of sign introduce the local Tits sign. -/
def IsChiFactors {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F))
    (art : Subgroup W → W → Kˣ) (p : D.Gauge) (χ : R → Kˣ → ℂˣ) (c : W → R → ℂˣ) : Prop :=
  (∀ w a, c w (D.neg a) = (c w a)⁻¹) ∧
  (∀ a, ∀ w ∈ D.weilFix q a, c w a = χ a (art (D.weilFix q a) w)) ∧
  ∀ w v a,
    let b := D.act (q w)⁻¹ a
    let d := D.act (q v)⁻¹ b
    c (w * v) a = c w a * c v b *
      (if (¬ (a ∈ p.pos ↔ b ∈ p.pos)) ∧ (¬ (b ∈ p.pos ↔ d ∈ p.pos)) then -1 else 1)

end CoverDatum

/-- The actual cochain admits a factorization before the labels are evaluated,
with the individual stabilizer values and signed multiplication law. -/
def ReductionFactorsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ), D.IsArtinFamily q art →
    ∀ χ, D.IsChi χ → ∀ (C : D.WeilChoice q) (p : D.Gauge),
      ∃ c, D.IsChiFactors q art p χ c ∧
        ∀ w, C.chiParameter art p χ w = D.factorPoint p (c w)

end Langlands.Endoscopy.Cover
