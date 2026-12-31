import Langlands.Endoscopy.Weighted.FacetHeckePresentation
import Langlands.Representation.Hecke.DoubleCoset
import Langlands.Representation.Hecke.LevelHeckeIntegralForm
import Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof

/-! # Level Hecke relations over real algebras -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open Nonstandard MeasureTheory Shimura Shimura.LevelHecke Langlands.Hecke

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Type*) [CommRing A] [Algebra ℝ A] (K : CompactOpenLevel G)

/-- Double coset products have integral structure constants. Consequently a real
linear combination of two double cosets valid over `ℂ` remains valid over `A`. -/
theorem transfer_product {g h x y : G} {r s : ℝ}
    (he : (doubleCoset K g * doubleCoset K h : LevelHeckeAlgebra ℂ K.subgroup) =
      algebraMap ℝ ℂ r • doubleCoset K x + algebraMap ℝ ℂ s • doubleCoset K y) :
    (doubleCoset K g * doubleCoset K h : LevelHeckeAlgebra A K.subgroup) =
      algebraMap ℝ A r • doubleCoset K x + algebraMap ℝ A s • doubleCoset K y := by
  classical
  apply (heckeAlgebraBasis A K).repr.injective
  ext i
  rw [← DoubleCoset.out_eq' i]
  let z := Quotient.out i
  have hc := DFunLike.congr_fun (congrArg (heckeAlgebraBasis ℂ K).repr he)
    (DoubleCoset.mk K.subgroup K.subgroup z)
  rw [heckeAlgebraBasis_repr_mul, ← heckeAlgebraBasis_mk ℂ K x, ← heckeAlgebraBasis_mk ℂ K y,
    map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply] at hc
  have hr : (heckeStructureConstant K K K g h z : ℝ) =
      r * (if DoubleCoset.mk K.subgroup K.subgroup x = DoubleCoset.mk K.subgroup K.subgroup z
        then 1 else 0) +
      s * (if DoubleCoset.mk K.subgroup K.subgroup y = DoubleCoset.mk K.subgroup K.subgroup z
        then 1 else 0) := by
    apply FaithfulSMul.algebraMap_injective ℝ ℂ
    simpa only [map_natCast, map_add, map_mul, apply_ite (algebraMap ℝ ℂ), map_zero, map_one] using hc
  rw [heckeAlgebraBasis_repr_mul, ← heckeAlgebraBasis_mk A K x, ← heckeAlgebraBasis_mk A K y,
    map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simpa only [map_natCast, map_add, map_mul, apply_ite (algebraMap ℝ A), map_zero, map_one] using
    congrArg (algebraMap ℝ A) hr

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]

theorem toCorner_doubleCoset (g : G) :
    LevelCorner.toCorner dg K.openSubgroup K.isCompact (doubleCoset K g) =
      HeckeAlgebra.Corner.doubleCoset K.openSubgroup K.isCompact dg g := by
  classical
  apply HeckeAlgebra.Corner.toHeckeAlgebra_injective dg K.openSubgroup K.isCompact
  apply HeckeAlgebra.ext
  intro x
  rw [LevelCorner.toCorner_apply, HeckeAlgebra.Corner.doubleCoset_apply]
  congr 1
  change (heckeElement ℂ K K g).val (x : G ⧸ K.subgroup) =
    (DoubleCoset.doubleCoset g K.subgroup K.subgroup).indicator (fun _ => (1 : ℂ)) x
  rw [heckeElement_apply, Set.indicator_apply, mk_mem_orbit_iff]

omit [Algebra ℝ A] in
theorem transfer_eq {g h : G}
    (he : HeckeAlgebra.Corner.doubleCoset K.openSubgroup K.isCompact dg g =
      HeckeAlgebra.Corner.doubleCoset K.openSubgroup K.isCompact dg h) :
    (doubleCoset K g : LevelHeckeAlgebra A K.subgroup) = doubleCoset K h := by
  apply doubleCoset_eq_of_mk_eq
  apply (doubleCoset_eq_iff ℂ K g h).mp
  apply LevelCorner.toCorner_injective dg K.openSubgroup K.isCompact
  rw [toCorner_doubleCoset, toCorner_doubleCoset, he]

/-- A complex corner realization supplies the operators for arbitrary real
algebra coefficients, without requiring a complex structure on the coefficients. -/
theorem level_hom {D : BasedDatum} {R : Set D.I} {k : Type*} [Field k] (t : Transport R k)
    (v₀ c₀ : ToralPoint D ℚ) (Lifts : t.iwahoriWeyl v₀ → G → Prop)
    (hl : ∀ n, ∃ g, Lifts n g)
    (φ : t.Hecke v₀ c₀ ℂ ≃ₐ[ℂ] HeckeAlgebra.Corner dg K.openSubgroup K.isCompact)
    (hφ : ∀ n g, Lifts n g → φ (t.heckeBasis v₀ c₀ ℂ n) =
      HeckeAlgebra.Corner.doubleCoset K.openSubgroup K.isCompact dg g) :
    ∃ ρ : t.Hecke v₀ c₀ A →ₐ[A] LevelHeckeAlgebra A K.subgroup,
      ∀ n g, Lifts n g → ρ (t.heckeBasis v₀ c₀ A n) = doubleCoset K g := by
  choose σ hσ using hl
  have hb n := hφ n _ (hσ n)
  let T (n : t.iwahoriWeyl v₀) := (doubleCoset K (σ n) : LevelHeckeAlgebra A K.subgroup)
  have hone : T 1 = 1 := by
    rw [← doubleCoset_one (R := A) K]
    apply transfer_eq A K dg
    rw [← hb, t.heckeBasis_one, map_one, HeckeAlgebra.Corner.doubleCoset_one]
  have hmul (m n : t.iwahoriWeyl v₀)
      (h : t.length c₀ ↑(m * n) = t.length c₀ m + t.length c₀ n) : T m * T n = T (m * n) := by
    have hc : (doubleCoset K (σ m) * doubleCoset K (σ n) : LevelHeckeAlgebra ℂ K.subgroup) =
        algebraMap ℝ ℂ 1 • doubleCoset K (σ (m * n)) + algebraMap ℝ ℂ 0 • doubleCoset K 1 := by
      rw [map_one, map_zero, one_smul, zero_smul, add_zero]
      apply LevelCorner.toCorner_injective dg K.openSubgroup K.isCompact
      rw [LevelCorner.toCorner_mul, toCorner_doubleCoset, toCorner_doubleCoset, toCorner_doubleCoset,
        ← hb, ← hb, ← hb, ← map_mul, t.heckeBasis_mul v₀ c₀ ℂ m n h]
    simpa only [map_one, map_zero, one_smul, zero_smul, add_zero] using transfer_product A K hc
  have hquad (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s) : T s * T s =
      algebraMap ℝ A (t.param c₀ s - 1) • T s + algebraMap ℝ A (t.param c₀ s) • (1 : LevelHeckeAlgebra A K.subgroup) := by
    rw [← doubleCoset_one (R := A) K]
    apply transfer_product A K
    apply LevelCorner.toCorner_injective dg K.openSubgroup K.isCompact
    rw [LevelCorner.toCorner_mul, map_add, map_smul, map_smul, toCorner_doubleCoset,
      toCorner_doubleCoset, HeckeAlgebra.Corner.doubleCoset_one, ← hb, ← map_mul,
      t.heckeBasis_quadratic v₀ c₀ ℂ s hs, map_add, map_smul, map_smul, map_one]
  obtain ⟨ρ, hρ, -⟩ := t.existsUnique_heckeHom v₀ c₀ A T hone hmul hquad
  refine ⟨ρ, fun n g hg => (hρ n).trans (transfer_eq A K dg ?_)⟩
  exact (hb n).symm.trans (hφ n g hg)

end Langlands.Endoscopy.Weighted.Facet.Bernstein
