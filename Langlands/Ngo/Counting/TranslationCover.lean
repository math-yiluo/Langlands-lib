import Langlands.AlgebraicGeometry.ClosedRationalPoints
import WeilConjectures.TraceFormula.Basic

/-! # Detecting disjoint open copies by rational points -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing Topology
open Langlands.AlgebraicGeometry.ClosedRationalPoints

namespace Langlands.Ngo.Counting.TranslationModel

universe u v

variable {K : Type u} [Field K] {X Y : Over (Spec (.of K))}

private lemma lift_point (j : X ⟶ Y) [IsOpenImmersion j.left] (y : RationalPoint Y)
    (hy : y.left (IsLocalRing.closedPoint K) ∈ Set.range j.left.base) :
    ∃ x : RationalPoint X, x ≫ j = y := by
  have h : Set.range y.left.base ⊆ Set.range j.left.base := by
    rintro _ ⟨a, rfl⟩
    have ha : a = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rwa [ha]
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left y.left h) ?_, ?_⟩
  · rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w y]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Over an algebraically closed field, open immersions into a locally finite type
scheme form a disjoint cover if they give a bijection from the disjoint union
of the rational points. -/
theorem disjoint_cover_of_bijective [IsAlgClosed K] [LocallyOfFiniteType Y.hom]
    {ι : Type v} (j : ι → (X ⟶ Y)) [∀ t, IsOpenImmersion (j t).left]
    (hj : Function.Bijective fun tx : ι × RationalPoint X ↦ tx.2 ≫ j tx.1) :
    (Pairwise fun t t' ↦ Disjoint (Set.range (j t).left.base) (Set.range (j t').left.base)) ∧
      (⋃ t, Set.range (j t).left.base) = Set.univ := by
  have hO (t : ι) : IsOpen (Set.range (j t).left.base) := (j t).left.isOpenEmbedding.isOpen_range
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  constructor
  · intro t s hts
    rw [Set.disjoint_left]
    intro z hzt hzs
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints
      (Z := Set.range (j t).left.base ∩ Set.range (j s).left.base) ⟨z, hzt, hzs⟩
      ((hO t).inter (hO s)).isLocallyClosed
    obtain ⟨y, rfl⟩ := exists_rationalPoint_of_isClosed c hc'
    obtain ⟨x, hx⟩ := lift_point (j t) y hc.1
    obtain ⟨x', hx'⟩ := lift_point (j s) y hc.2
    exact hts (congrArg Prod.fst (hj.1 (a₁ := (t, x)) (a₂ := (s, x')) (hx.trans hx'.symm)))
  · by_contra hn
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
      (isOpen_iUnion hO).isClosed_compl.isLocallyClosed
    obtain ⟨y, rfl⟩ := exists_rationalPoint_of_isClosed c hc'
    obtain ⟨⟨t, x⟩, rfl⟩ := hj.2 y
    exact hc (Set.mem_iUnion.mpr ⟨t, x.left (IsLocalRing.closedPoint K), rfl⟩)

end Langlands.Ngo.Counting.TranslationModel
