import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! Exhaustion by actual ordered segment products. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- Zelevinsky's Theorem 6.1(c) over a nonarchimedean local field. Every
irreducible smooth representation is the strong socle of an actual
precedence-ordered product of segment socles, with the stated total degree. -/
def MultisegmentSocleExhaustionStatement
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ) (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
    π.IsIrreducible →
    ∃ a : Multisegment.{max uF uV,uF} T, a.degree = n ∧
      ∃ d : SegmentProductDatum.{max uF uV,uF} T n, d.multisegment = a ∧ d.IsZelevinskySocle π

end Langlands.AllFieldBZ.Classification
