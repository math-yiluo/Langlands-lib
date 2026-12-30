import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Representation.Hecke.DoubleCoset
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DoubleCosetMeasure

/-! # A criterion for realizing the Hecke presentation by double cosets -/

namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard MeasureTheory Hecke Hecke.TestFunction Hecke.HeckeAlgebra
open Hecke.HeckeAlgebra.Corner HarishChandraSchwartz

universe i x y r u

/-- A multiplicative lifting relation realizing the double-coset partition, indices
and rank-one subgroups identifies the presented algebra with the full corner. -/
def HeckeCornerCriterionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ} (L : t.iwahoriWeyl v₀ → G → Prop),
    (∀ n, ∃ g, L n g) →
    (L 1 1) →
    (∀ m n g h, L m g → L n h → L (m * n) (g * h)) →
    (∀ n g h, L n g → L n h → g ∈ doubleCosetSet K h) →
    (∀ x : G, ∃! n, ∃ g, L n g ∧ x ∈ doubleCosetSet K g) →
    (∀ n g, L n g → (doubleCosetIndex K.toSubgroup g : ℝ) = t.param c₀ n) →
    (∀ m n : t.iwahoriWeyl v₀,
      t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n →
      t.param c₀ ↑(m * n) = t.param c₀ m * t.param c₀ n) →
    (∀ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s → ∀ g, L s g →
      g ∉ K ∧ ∃ P : Subgroup G, (P : Set G) = (K : Set G) ∪ doubleCosetSet K g) →
    (Submodule.span ℂ (Set.range (t.heckeBasis v₀ c₀ ℂ)) = ⊤) →
    ∃ φ : t.Hecke v₀ c₀ ℂ ≃ₐ[ℂ] Corner μ K hK,
      ∀ n g, L n g → φ (t.heckeBasis v₀ c₀ ℂ n) = doubleCoset K hK μ g

end Langlands.Endoscopy.Weighted.Facet.Transport
