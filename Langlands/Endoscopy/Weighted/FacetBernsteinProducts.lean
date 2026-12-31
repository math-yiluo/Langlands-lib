import Langlands.Shimura.LevelHeckeBasis
import Mathlib.Basic.Real.Basic

/-! # Intermediate cosets in products of level operators -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open Shimura Shimura.LevelHecke Classical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : CompactOpenLevel G)

/-- The cosets contributing at `x` to the coefficient of the product at `g,h`. -/
private def factors (g h x : G) : Finset (HeckeCosets K K g) :=
  Finset.univ.filter fun q => ((q.out : G) * g)⁻¹ * x ∈
    DoubleCoset.doubleCoset h K.subgroup K.subgroup

private theorem mem_factors (g h x : G) (a : K.subgroup) :
    (a : HeckeCosets K K g) ∈ factors K g h x ↔
      ((a : G) * g)⁻¹ * x ∈ DoubleCoset.doubleCoset h K.subgroup K.subgroup := by
  let q : HeckeCosets K K g := a
  have hq : cosetPoint K K g q = (((q.out : G) * g : G) : G ⧸ K.subgroup) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hk : ((a : G) * g)⁻¹ * ((q.out : G) * g) ∈ K.subgroup := QuotientGroup.eq.mp hq
  rw [factors, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simpa only [mul_inv_cancel_left] using
    inv_mul_mem_doubleCoset_mul_right K.subgroup K.subgroup h x ((a : G) * g) hk

private theorem one_mem_factors (g h : G) :
    ((1 : K.subgroup) : HeckeCosets K K g) ∈ factors K g h (g * h) := by
  rw [mem_factors, Subgroup.coe_one, one_mul, inv_mul_cancel_left]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

private def value (x : G) : LevelHeckeAlgebra ℝ K.subgroup →ₗ[ℝ] ℝ where
  toFun a := a.1 (x : G ⧸ K.subgroup)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem value_double (x g : G) : value K x (doubleCoset K g) =
    if x ∈ DoubleCoset.doubleCoset g K.subgroup K.subgroup then 1 else 0 := by
  change (heckeElement ℝ K K g).val (x : G ⧸ K.subgroup) = _
  rw [heckeElement_apply]
  exact if_congr (mk_mem_orbit_iff K.subgroup K.subgroup g x) rfl rfl

private theorem value_product (g h : G) :
    value K (g * h) (doubleCoset K g * doubleCoset K h) = (factors K g h (g * h)).card :=
  heckeMul_heckeElement_apply ℝ K K K g h (g * h)

/-- The elementary product `g*h` is in the support, even in a descent. -/
theorem product_support {g h a b : G} {r s : ℝ}
    (he : (doubleCoset K g * doubleCoset K h : LevelHeckeAlgebra ℝ K.subgroup) =
      r • doubleCoset K a + s • doubleCoset K b) :
    g * h ∈ DoubleCoset.doubleCoset a K.subgroup K.subgroup ∨
      g * h ∈ DoubleCoset.doubleCoset b K.subgroup K.subgroup := by
  by_contra! hn
  have hc := value_product K g h
  rw [he, map_add, map_smul, map_smul, value_double, value_double, ite_eq_right hn.1,
    ite_eq_right hn.2, smul_zero, smul_zero, add_zero] at hc
  exact (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (one_mem_factors K g h))) hc.symm

/-- For a single standard term with coefficient one the intermediate coset is unique. -/
theorem product_unique {g h z : G}
    (he : (doubleCoset K g * doubleCoset K h : LevelHeckeAlgebra ℝ K.subgroup) = doubleCoset K z) :
    g * h ∈ DoubleCoset.doubleCoset z K.subgroup K.subgroup ∧
      ∀ y ∈ DoubleCoset.doubleCoset g K.subgroup K.subgroup,
        y⁻¹ * (g * h) ∈ DoubleCoset.doubleCoset h K.subgroup K.subgroup → g⁻¹ * y ∈ K.subgroup := by
  have hz : g * h ∈ DoubleCoset.doubleCoset z K.subgroup K.subgroup := by
    apply or_self_iff.mp
    apply product_support K (r := 1) (s := 0)
    rwa [one_smul, zero_smul, add_zero]
  have hc := value_product K g h
  rw [he, value_double, ite_eq_left hz] at hc
  have hc' : (factors K g h (g * h)).card = 1 := by exact_mod_cast hc.symm
  refine ⟨hz, ?_⟩
  intro y hy hy'
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  have hq : ((⟨a, ha⟩ : K.subgroup) : HeckeCosets K K g) ∈ factors K g h (g * h) :=
    (mem_factors K g h _ _).mpr
      ((inv_mul_mem_doubleCoset_mul_right K.subgroup K.subgroup h _ (a * g) hb).mp hy')
  have heq := Finset.card_le_one.mp hc'.le _ (one_mem_factors K g h) _ hq
  have hm := congrArg (cosetPoint K K g) heq
  rw [cosetPoint_mk, cosetPoint_mk, Subgroup.coe_one, one_mul] at hm
  rw [← mul_assoc]
  exact K.subgroup.mul_mem (QuotientGroup.eq.mp hm) hb

end Langlands.Endoscopy.Weighted.Facet.Bernstein
