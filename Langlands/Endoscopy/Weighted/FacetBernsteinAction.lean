import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.GroupTheory.DoubleCoset

/-! # A cyclic vector for the level Hecke action on a principal series -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open Shimura Shimura.LevelHecke Whittaker
open scoped Pointwise

variable {G A : Type*} [Group G] [CommRing A]

/-- The transformation laws for scalar-valued functions in the principal series. -/
def Transforms (P K : Subgroup G) (χ f : G → A) : Prop :=
  (∀ g, ∀ z ∈ K, f (g * z) = f g) ∧ ∀ p ∈ P, ∀ g, f (p * g) = χ p * f g

variable {P K : Subgroup G} {χ : G → A}

open Classical in
/-- The section with support in the identity cell, normalized by the spherical section. -/
def identityCell (P K : Subgroup G) (χ : G → A) (g : G) : A :=
  if ∃ p ∈ P, ∃ z ∈ K, g = p * z then χ g else 0

theorem identityCell_support {g : G} (hg : identityCell P K χ g ≠ 0) :
    ∃ p ∈ P, ∃ z ∈ K, g = p * z := by
  classical
  by_contra hn
  exact hg (ite_eq_right hn)

theorem identityCell_on
    {g : G} (hg : g ∈ P) : identityCell P K χ g = χ g := by
  classical
  exact ite_eq_left ⟨g, hg, 1, K.one_mem, (mul_one g).symm⟩

theorem identityCell_transforms (hχ : Transforms P K χ χ) :
    Transforms P K χ (identityCell P K χ) := by
  classical
  constructor
  · intro g z hz
    have e : (∃ p ∈ P, ∃ k ∈ K, g * z = p * k) ↔ (∃ p ∈ P, ∃ k ∈ K, g = p * k) := by
      constructor
      · rintro ⟨p, hp, k, hk, he⟩
        exact ⟨p, hp, k * z⁻¹, K.mul_mem hk (K.inv_mem hz), by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩
      · rintro ⟨p, hp, k, hk, rfl⟩
        exact ⟨p, hp, k * z, K.mul_mem hk hz, mul_assoc ..⟩
    simp only [identityCell, e, hχ.1 g z hz]
  · intro p hp g
    have e : (∃ p' ∈ P, ∃ z ∈ K, p * g = p' * z) ↔ (∃ p' ∈ P, ∃ z ∈ K, g = p' * z) := by
      constructor
      · rintro ⟨p', hp', z, hz, he⟩
        exact ⟨p⁻¹ * p', P.mul_mem (P.inv_mem hp) hp', z, hz, by rw [mul_assoc, ← he, inv_mul_cancel_left]⟩
      · rintro ⟨p', hp', z, hz, rfl⟩
        exact ⟨p * p', P.mul_mem hp hp', z, hz, (mul_assoc ..).symm⟩
    simp only [identityCell, e, hχ.2 p hp g, mul_ite, mul_zero]

/-- The identity cell as a vector fixed under right translation. -/
def cyclic (hχ : Transforms P K χ χ) : fixedVectors (rightTranslation A G) K :=
  ⟨identityCell P K χ, fun z => funext fun g => (identityCell_transforms hχ).1 g z z.property⟩

theorem fixed_right (v : fixedVectors (rightTranslation A G) K) (x : G) (k : G) (hk : k ∈ K) :
    v.val (x * k) = v.val x := congrFun (v.property ⟨k, hk⟩) x

theorem acts_transforms (a : LevelHeckeAlgebra A K) (v : fixedVectors (rightTranslation A G) K)
    (hv : Transforms P K χ v.val) : Transforms P K χ (a • v).val := by
  refine ⟨fixed_right _, ?_⟩
  intro p hp g
  have e := heckeAct_apply (rightTranslation A G) K K a v
  change (heckeAct (rightTranslation A G) K K a v).val (p * g) =
    χ p * (heckeAct (rightTranslation A G) K K a v).val g
  rw [e, Finsupp.sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change a.val q * v.val (p * g * q.out) = χ p * (a.val q * v.val (g * q.out))
  rw [mul_assoc p, hv.2 p hp, mul_left_comm]

section Orbit

variable {H : Type*} [Ring H] [Algebra A H]
  (φ : H →ₐ[A] LevelHeckeAlgebra A K) (hχ : Transforms P K χ χ)

/-- Apply the level image to the section supported on the identity cell. -/
def orbit : H →ₗ[A] (G → A) where
  toFun h := (φ h • cyclic hχ).val
  map_add' x y := by rw [map_add, add_smul]; rfl
  map_smul' r x := by rw [map_smul, smul_assoc]; rfl

theorem orbit_transforms (h : H) : Transforms P K χ (orbit φ hχ h) :=
  acts_transforms (φ h) (cyclic hχ) (identityCell_transforms hχ)

theorem orbit_one : orbit φ hχ 1 = identityCell P K χ := by
  change (φ 1 • cyclic hχ).val = _
  rw [map_one, one_smul]
  rfl

theorem orbit_mul (x y : H) : orbit φ hχ (x * y) = (φ x • φ y • cyclic hχ).val := by
  change (φ (x * y) • cyclic hχ).val = _
  rw [map_mul, mul_smul]

theorem orbit_kills_span {S : Set H} (hs : ∀ x ∈ S, orbit φ hχ x = 0) :
    ∀ h ∈ Submodule.span H S, orbit φ hχ h = 0 := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have e : φ x • cyclic hχ = 0 := Subtype.ext hx
    rw [smul_eq_mul, orbit_mul, e, smul_zero]
    rfl

end Orbit

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G]
  {L : CompactOpenLevel G} {U : Subgroup G}
  (hχ : Transforms P L.subgroup χ χ)

include hχ in
omit [IsTopologicalGroup G] in
/-- On the special compact the identity cell is the characteristic function of the level. -/
theorem identityCell_compact (hU : L.subgroup ≤ U) (hP : P ⊓ U ≤ L.subgroup)
    (h1 : χ 1 = 1) {x : G} (hx : x ∈ U) [Decidable (x ∈ L.subgroup)] :
    identityCell P L.subgroup χ x = if x ∈ L.subgroup then 1 else 0 := by
  classical
  split_ifs with h
  · have h' := (identityCell_transforms hχ).1 1 x h
    rw [one_mul, identityCell_on P.one_mem, h1] at h'
    exact h'
  · by_contra hn
    obtain ⟨p, hp, z, hz, rfl⟩ := identityCell_support hn
    have hu : p ∈ U := by simpa using U.mul_mem hx (U.inv_mem (hU hz))
    exact h (L.subgroup.mul_mem (hP ⟨hp, hu⟩) hz)

theorem doubleCoset_apply (g x : G) (v : fixedVectors (rightTranslation A G) L.subgroup) :
    ((doubleCoset L g : LevelHeckeAlgebra A L.subgroup) • v).val x =
      ∑ q : HeckeCosets L L g, cosetTerm (rightTranslation A G) L L g v q x := by
  rw [doubleCoset_smul, heckeOperator_apply, Finset.sum_apply]

/-- A finite Weyl translate restricts to the indicator of the inverse double coset. -/
theorem finite_evaluation (hU : L.subgroup ≤ U) (hP : P ⊓ U ≤ L.subgroup) (h1 : χ 1 = 1)
    {g x : G} (hg : g ∈ U) (hx : x ∈ U)
    [Decidable (x⁻¹ ∈ DoubleCoset.doubleCoset g L.subgroup L.subgroup)] :
    ((doubleCoset L g : LevelHeckeAlgebra A L.subgroup) • cyclic hχ).val x =
      if x⁻¹ ∈ DoubleCoset.doubleCoset g L.subgroup L.subgroup then 1 else 0 := by
  classical
  rw [doubleCoset_apply]
  have e (k : L.subgroup) :
      cosetTerm (rightTranslation A G) L L g (cyclic hχ) (k : HeckeCosets L L g) x =
        if x * ((k : G) * g) ∈ L.subgroup then 1 else 0 :=
    identityCell_compact hχ hU hP h1 (U.mul_mem hx (U.mul_mem (hU k.property) hg))
  split_ifs with h
  · obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
    have ha' : x * (a * g) ∈ L.subgroup := by
      have : x * (a * g) = b⁻¹ := by rw [eq_inv_iff_mul_eq_one, mul_assoc x, ← he, mul_inv_cancel]
      rw [this]
      exact L.subgroup.inv_mem hb
    let q₀ : HeckeCosets L L g := (⟨a, ha⟩ : L.subgroup)
    rw [Finset.sum_eq_single q₀]
    · exact (e ⟨a, ha⟩).trans (ite_eq_left ha')
    · intro q _ hq
      induction q using QuotientGroup.induction_on with
      | H k =>
        rw [e]
        refine ite_eq_right fun hk => hq (cosetPoint_injective L L g (QuotientGroup.eq.mpr ?_))
        change ((k : G) * g)⁻¹ * (a * g) ∈ L.subgroup
        simpa [mul_assoc] using L.subgroup.mul_mem (L.subgroup.inv_mem hk) ha'
    · exact fun hn => (hn (Finset.mem_univ q₀)).elim
  · refine Finset.sum_eq_zero fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H k =>
      rw [e]
      refine ite_eq_right fun hk => h (DoubleCoset.mem_doubleCoset.mpr
        ⟨k, k.property, _, L.subgroup.inv_mem hk, ?_⟩)
      group

/-- If a translate meets the identity cell only through its distinguished coset,
then the cyclic section is an eigenvector. -/
theorem translation_eigen (hU : L.subgroup ≤ U) (hP : P ⊓ U ≤ L.subgroup) (h1 : χ 1 = 1)
    (hcover : ∀ x, ∃ p ∈ P, ∃ u ∈ U, x = p * u)
    {a : G} (ha : a ∈ P)
    (hunique : ∀ u ∈ U, (∃ p ∈ P, ∃ z ∈ L.subgroup, u * a = p * z) →
      u ∈ L.subgroup ∧ a⁻¹ * u * a ∈ L.subgroup) :
    (doubleCoset L a : LevelHeckeAlgebra A L.subgroup) • cyclic hχ = χ a • cyclic hχ := by
  classical
  let v := (doubleCoset L a : LevelHeckeAlgebra A L.subgroup) • cyclic hχ
  have hv : Transforms P L.subgroup χ v.val :=
    acts_transforms _ (cyclic hχ) (identityCell_transforms hχ)
  have hv1 : v.val 1 = χ a := by
    unfold v
    rw [doubleCoset_apply, Finset.sum_eq_single ((1 : L.subgroup) : HeckeCosets L L a)]
    · change identityCell P L.subgroup χ (1 * (1 * a)) = _
      rw [one_mul, one_mul, identityCell_on ha]
    · intro q _ hq
      induction q using QuotientGroup.induction_on with
      | H k =>
        change identityCell P L.subgroup χ (1 * ((k : G) * a)) = 0
        rw [one_mul]
        by_contra hn
        have hk := (hunique k (hU k.property) (identityCell_support hn)).2
        apply hq
        symm
        apply QuotientGroup.eq.mpr
        rw [inv_one, one_mul]
        exact Subgroup.mem_subgroupOf.mpr (mem_heckeLevel.mpr ⟨k.property, hk⟩)
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  have hu (u : G) (hu : u ∈ U) : v.val u = χ a * identityCell P L.subgroup χ u := by
    rw [identityCell_compact hχ hU hP h1 hu]
    split_ifs with hk
    · rw [mul_one, ← hv1, ← hv.1 1 u hk, one_mul]
    · rw [mul_zero]
      unfold v
      rw [doubleCoset_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      induction q using QuotientGroup.induction_on with
      | H k =>
        change identityCell P L.subgroup χ (u * ((k : G) * a)) = 0
        rw [← mul_assoc]
        by_contra hn
        have h := (hunique _ (U.mul_mem hu (hU k.property)) (identityCell_support hn)).1
        exact hk (by simpa using L.subgroup.mul_mem h (L.subgroup.inv_mem k.property))
  apply Subtype.ext
  funext x
  change v.val x = χ a * identityCell P L.subgroup χ x
  obtain ⟨p, hp, u, h, rfl⟩ := hcover x
  rw [hv.2 _ hp, hu u h, (identityCell_transforms hχ).2 _ hp, mul_left_comm]

end Compact
end Langlands.Endoscopy.Weighted.Facet.Bernstein
