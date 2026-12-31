import Langlands.Endoscopy.Weighted.FacetHeckeCornerCriterionStatement
import Langlands.Endoscopy.Weighted.FacetHeckePresentation
import Langlands.Endoscopy.Weighted.FacetHeckeConvolution
import Langlands.Representation.Hecke.MassIndicatorProducts

/-! # From alcove double cosets to the algebra equivalence -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard MeasureTheory Hecke Hecke.TestFunction Hecke.HeckeAlgebra
open Hecke.HeckeAlgebra.Corner HarishChandraSchwartz

universe i x y r u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

private theorem independent_doubleCoset {ι : Type*} (g : ι → G)
    (h : ∀ i j, g i ∈ doubleCosetSet K (g j) → i = j) :
    LinearIndependent ℂ (fun i => doubleCoset K hK μ (g i)) := by
  classical
  rw [linearIndependent_iff']
  intro S a ha i hi
  have hev := congrArg (evalLinear K hK μ (g i)) ha
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at hev
  · rw [map_smul, evalLinear_apply, doubleCoset_apply,
      Set.indicator_of_mem (mem_doubleCosetSet_self K _), mul_one, smul_eq_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_right (inv_ne_zero (compactOpen_complex_mass_ne_zero μ K hK))
  · intro j _ hj
    have hn : g i ∉ doubleCosetSet K (g j) := fun hm => hj (h i j hm).symm
    rw [map_smul, evalLinear_apply, doubleCoset_apply, Set.indicator_of_notMem hn,
      mul_zero, smul_zero]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}

/-- Realization criterion using a multiplicative lifting relation, the Bruhat
partition, the index formula and the rank-one subgroups. -/
theorem exists_heckeCornerEquiv (L : t.iwahoriWeyl v₀ → G → Prop)
    (hlift : ∀ n, ∃ g, L n g)
    (hone : L 1 1)
    (hmul : ∀ m n g h, L m g → L n h → L (m * n) (g * h))
    (heq : ∀ n g h, L n g → L n h → g ∈ doubleCosetSet K h)
    (hbr : ∀ x : G, ∃! n, ∃ g, L n g ∧ x ∈ doubleCosetSet K g)
    (hind : ∀ n g, L n g → (doubleCosetIndex K.toSubgroup g : ℝ) = t.param c₀ n)
    (hpar : ∀ m n : t.iwahoriWeyl v₀,
      t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n →
      t.param c₀ ↑(m * n) = t.param c₀ m * t.param c₀ n)
    (hsub : ∀ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s → ∀ g, L s g →
      g ∉ K ∧ ∃ P : Subgroup G, (P : Set G) = (K : Set G) ∪ doubleCosetSet K g)
    (hspan : Submodule.span ℂ (Set.range (t.heckeBasis v₀ c₀ ℂ)) = ⊤) :
    ∃ φ : t.Hecke v₀ c₀ ℂ ≃ₐ[ℂ] Corner μ K hK,
      ∀ n g, L n g → φ (t.heckeBasis v₀ c₀ ℂ n) = doubleCoset K hK μ g := by
  classical
  choose g hg using hlift
  let T := fun n => doubleCoset K hK μ (g n)
  have hT (n x) (hx : L n x) : T n = doubleCoset K hK μ x :=
    doubleCoset_eq_of_mem K hK μ (heq n _ _ (hg n) hx)
  have h1 : T 1 = 1 := (hT 1 1 hone).trans (doubleCoset_one K hK μ)
  have hm (m n : t.iwahoriWeyl v₀)
      (h : t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n) : T m * T n = T (m * n) := by
    have hl := hmul _ _ _ _ (hg m) (hg n)
    rw [hT _ _ hl]
    apply doubleCoset_mul_of_index_mul
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, hind _ _ hl, hind _ _ (hg m), hind _ _ (hg n), hpar _ _ h]
  have hq (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s) :
      T s * T s = algebraMap ℝ ℂ (t.param c₀ s - 1) • T s +
        algebraMap ℝ ℂ (t.param c₀ s) • (1 : Corner μ K hK) := by
    obtain ⟨hgs, P, hp⟩ := hsub s hs _ (hg s)
    rw [← hind _ _ (hg s), map_sub, map_one, map_natCast]
    exact doubleCoset_quadratic_of_subgroup K hK μ _ hgs P hp
  obtain ⟨φ, hφ, _⟩ := t.existsUnique_heckeHom v₀ c₀ ℂ T h1 hm hq
  have hcomp : φ.toLinearMap ∘ t.heckeBasis v₀ c₀ ℂ = T := funext hφ
  have hbij : Function.Bijective φ.toLinearMap := by
    refine LinearMap.bijective_of_linearIndependent_of_span_eq_top hspan ?_ ?_
    · rw [hcomp]
      apply independent_doubleCoset
      intro m n h
      exact (hbr (g m)).unique ⟨_, hg m, mem_doubleCosetSet_self K _⟩ ⟨_, hg n, h⟩
    · rw [hcomp]
      apply top_unique
      rw [← span_range_doubleCoset K hK μ]
      apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, ⟨y, hy, hx⟩, _⟩ := hbr x
      exact ⟨n, (hT n y hy).trans (doubleCoset_eq_of_mem K hK μ hx).symm⟩
  exact ⟨AlgEquiv.ofBijective φ hbij, fun n x hx => (hφ n).trans (hT n x hx)⟩

theorem heckeCornerCriterion : HeckeCornerCriterionStatement.{i,x,y,r,u} := by
  intro G _ _ _ _ _ _ K hK μ _ D R k _ t v₀ c₀ L
  exact exists_heckeCornerEquiv K hK μ L

end Langlands.Endoscopy.Weighted.Facet.Transport
