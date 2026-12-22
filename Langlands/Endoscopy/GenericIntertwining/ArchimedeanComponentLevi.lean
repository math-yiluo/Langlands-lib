import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentFlat
import Langlands.Representation.RealReductive.LanglandsDecompositionReduction
import Mathlib.Topology.LocalAtTarget

/-! Full Levi of a reflection-stable parabolic and restriction of inducing data. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H]
  {G : Type w} [Group G] [TopologicalSpace G] (c : Component H G)
  (L : Subgroup H) (ht : ∀ x ∈ L, c.τ x ∈ L)

/-- Enlarge a normalized subgroup by the reflection. -/
def enlarge (ht : ∀ x ∈ L, c.τ x ∈ L) : Subgroup G where
  carrier := {g | ∃ x ∈ L, g = c.inc x ∨ g = c.ε * c.inc x}
  one_mem' := ⟨1,L.one_mem,Or.inl (map_one _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl|rfl⟩ ⟨y,hy,rfl|rfl⟩
    · exact ⟨x * y,L.mul_mem hx hy,Or.inl (map_mul _ _ _).symm⟩
    · refine ⟨c.τ x * y,L.mul_mem (ht x hx) hy,Or.inr ?_⟩
      rw [← mul_assoc,c.mul_ε,map_mul,mul_assoc]
    · exact ⟨x * y,L.mul_mem hx hy,Or.inr (by rw [map_mul,mul_assoc])⟩
    · refine ⟨c.τ x * y,L.mul_mem (ht x hx) hy,Or.inl ?_⟩
      rw [mul_assoc,← mul_assoc (c.inc x),c.mul_ε,← mul_assoc,← mul_assoc,c.square,one_mul,map_mul]
  inv_mem' := by
    rintro _ ⟨x,hx,rfl|rfl⟩
    · exact ⟨x⁻¹,L.inv_mem hx,Or.inl (map_inv _ _).symm⟩
    · refine ⟨c.τ x⁻¹,ht _ (L.inv_mem hx),Or.inr ?_⟩
      rw [mul_inv_rev,c.inv_ε,← map_inv c.inc,c.mul_ε]

theorem enlarge_preimage (x : H) : c.inc x ∈ c.enlarge L ht ↔ x ∈ L := by
  constructor
  · rintro ⟨y,hy,h|h⟩
    · exact c.embedding.injective h ▸ hy
    · exact (c.chart_disjoint x y h).elim
  · exact fun h => ⟨x,h,Or.inl rfl⟩

theorem enlarge_reflection : c.ε ∈ c.enlarge L ht :=
  ⟨1,L.one_mem,Or.inr (by rw [map_one,mul_one])⟩

private theorem sub_embedding (B : Subgroup G) (hh : ∀ x, c.inc x ∈ B ↔ x ∈ L) :
    Topology.IsOpenEmbedding (fun x : L => (⟨c.inc x, (hh x).mpr x.property⟩ : B)) := by
  have eq : L = B.comap c.inc := SetLike.ext fun x => (hh x).symm
  subst L
  exact c.embedding.restrictPreimage (B : Set G)

/-- The inclusion and reflection restricted to the enlarged subgroup. -/
def subgroupCharts : Component L (c.enlarge L ht) where
  inc := (c.inc.comp L.subtype).codRestrict _ (fun x => (c.enlarge_preimage L ht x).mpr x.property)
  embedding := c.sub_embedding L _ (c.enlarge_preimage L ht)
  ε := ⟨c.ε,c.enlarge_reflection L ht⟩
  square := Subtype.ext c.square
  outside x h := c.outside x (congrArg Subtype.val h)
  cover g := by
    obtain ⟨x,hx,h|h⟩ := g.property
    · exact Or.inl ⟨⟨x,hx⟩, Subtype.ext h⟩
    · exact Or.inr ⟨⟨x,hx⟩, Subtype.ext h⟩
  τ :=
    { toFun x := ⟨c.τ x,ht x x.property⟩
      invFun x := ⟨c.τ x,ht x x.property⟩
      left_inv x := Subtype.ext (c.twist_twice x)
      right_inv x := Subtype.ext (c.twist_twice x)
      map_mul' x y := Subtype.ext (map_mul c.τ (x : H) (y : H)) }
  conj x := Subtype.ext (c.conj x)

variable {c} [IsTopologicalGroup H] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)

namespace Realized

theorem stable_levi (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
    (x : H) (hx : x ∈ P.leviSubgroup) : c.τ x ∈ P.leviSubgroup := by
  apply (r.inclusion.mem_levi P _).mp
  have h := (WeylLift.conj_mem_levi_iff (P := r.inclusion.ambient P)
    (Q := r.inclusion.ambient P) c.ε (r.stable_split P hp) (c.inc x)).mpr
      ((r.inclusion.mem_levi P x).mpr hx)
  change c.inc (c.τ x) ∈ _
  rw [c.conj]
  rwa [c.inv_ε] at h

/-- Levi including the reflection even when it acts nontrivially on the split part. -/
abbrev fullLevi := c.enlarge P.leviSubgroup (r.stable_levi P hp)

abbrev leviCharts : Component P.leviSubgroup (r.fullLevi P hp) :=
  c.subgroupCharts P.leviSubgroup (r.stable_levi P hp)

theorem fullLevi_le_parabolic : r.fullLevi P hp ≤ (r.inclusion.ambient P).parabolicSubgroup := by
  rintro _ ⟨x,hx,hg⟩
  have h : c.inc x ∈ (r.inclusion.ambient P).parabolicSubgroup :=
    (r.inclusion.mem_parabolic P x).mpr (P.leviSubgroup_le_parabolicSubgroup hx)
  rcases hg with rfl|rfl
  · exact h
  · exact (r.inclusion.ambient P).parabolicSubgroup.mul_mem hp h

theorem levi_compact (x : P.leviSubgroup) :
    (r.leviCharts P hp).inc x ∈ R.maximalCompact.subgroupOf (r.fullLevi P hp) ↔
      x ∈ P.leviGroup.maximalCompact := by
  rw [P.leviGroup_maximalCompact]
  exact r.inclusion.mem_compact x

variable (π : HilbertRepresentation.{w,d} (r.fullLevi P hp))
local notation "C" => leviCharts r P hp

/-- Restriction of the full coefficient to the connected pair's zero Levi. -/
abbrev zeroCoefficient : HilbertRepresentation.{v,d} P.zeroLeviSubgroup :=
  ((C).onSubgroup π).comap (Subgroup.inclusion (fun _ hx => hx.1))
    (continuous_subtype_val.subtype_mk _)

theorem zero_flat {ν : P.ComplexDual} (hν : (r.selfOuter P hp).parameter ν = ν) :
    c.FlatAt (r.zeroCoefficient P hp π) (some (π.action (C).ε)) ν := by
  apply (r.selfOuter P hp).flatAt _ _ hν
  · intro x
    change (π.action (C).ε * π.action (C).ε) x = x
    rw [← map_mul, (C).square, map_one]
    rfl
  · intro m x
    let y : P.leviSubgroup := ⟨m,m.property.1⟩
    change (π.action (C).ε * π.action ((C).inc ((C).τ y))) x =
      (π.action ((C).inc y) * π.action (C).ε) x
    rw [← map_mul, ← map_mul, (C).mul_ε]

variable [MeasurableSpace P.leviGroup.zeroGroup] [BorelSpace P.leviGroup.zeroGroup]
  [MeasurableSpace (r.fullLevi P hp)] [BorelSpace (r.fullLevi P hp)]
  {μ : Measure P.leviGroup.zeroGroup}

theorem levi_tempered (h : (C).Tempered π P.leviGroup μ
    (R.maximalCompact.subgroupOf (r.fullLevi P hp))) :
    IsTempered P.leviGroup ((C).onSubgroup π) μ :=
  h.restrict r.compact (r.levi_compact P hp)

end Realized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
