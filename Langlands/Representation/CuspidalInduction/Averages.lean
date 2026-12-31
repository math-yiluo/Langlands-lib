import Langlands.Representation.CuspidalInduction.Statement
import Langlands.Representation.Compact.NormalizedAverageLaws

/-! Compact-open averages on a smooth field-valued representation of the full group.
No compactness of the ambient group and no inner product on the representation are required. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type w} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}

/-- Specify the subgroup first, so the comparison of two means reduces to subgroup calculus. -/
structure CompactOpenData (κ : Type uk) [Field κ] (G : Type u) [Group G] [TopologicalSpace G] where
  H : Subgroup G
  opened : IsOpen (H : Set G)
  compact : IsCompact (H : Set G)
  units : InvertibleProOrder κ H

namespace CompactOpenData
variable (A B C : CompactOpenData κ G) (hπ : IsSmooth π)

def group : OpenSubgroup G := ⟨A.H,A.opened⟩

def avg (h : IsSmooth π) : Module.End κ V := normalizedAverage π h A.H A.compact A.units

theorem mapsToFixed (v : V) : A.avg hπ v ∈ fixedVectors π A.H :=
  fun g => normalizedAverage_fixed π hπ A.H A.compact A.units g.property v

theorem onFixed {v : V} (hv : v ∈ fixedVectors π A.H) : A.avg hπ v = v :=
  normalizedAverage_id π hπ A.H A.compact A.units fun _ hg => hv ⟨_,hg⟩

theorem avg_idempotent (v : V) : A.avg hπ (A.avg hπ v) = A.avg hπ v :=
  A.onFixed hπ (A.mapsToFixed hπ v)

theorem image : LinearMap.range (A.avg hπ) = fixedVectors π A.H := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact A.mapsToFixed hπ v
  · exact fun v hv => ⟨v, A.onFixed hπ hv⟩

theorem left {g : G} (hg : g ∈ A.H) (v : V) :
    π g (A.avg hπ v) = A.avg hπ v := A.mapsToFixed hπ v ⟨g,hg⟩

theorem right {g : G} (hg : g ∈ A.H) (v : V) :
    A.avg hπ (π g v) = A.avg hπ v :=
  normalizedAverage_apply π hπ A.H A.compact A.units hg v

/-- A linear map constant on a finite orbit takes the same value at its mean.
The codomain can have a different carrier universe. -/
theorem constant_on_orbit (T : V →ₗ[κ] W) (v : V) (w : W)
    (h : ∀ g ∈ A.H, T (π g v) = w) : T (A.avg hπ v) = w :=
  map_normalizedAverage_const π hπ A.H A.compact A.units T v w h

theorem nested (h : A.H ≤ B.H) (v : V) :
    A.avg hπ (B.avg hπ v) = B.avg hπ v ∧
    B.avg hπ (A.avg hπ v) = B.avg hπ v := by
  constructor
  · exact A.onFixed hπ fun g => B.left hπ (h g.property) v
  · exact A.constant_on_orbit hπ (B.avg hπ) v _ fun _ hg => B.right hπ (h hg) v

theorem insert (factor : ∀ g ∈ C.H, ∃ a ∈ A.H, ∃ b ∈ B.H, a * b = g)
    (v : V) : A.avg hπ (C.avg hπ (B.avg hπ v)) = A.avg hπ (B.avg hπ v) := by
  apply C.constant_on_orbit hπ
  intro g hg
  obtain ⟨a,ha,b,hb,rfl⟩ := factor g hg
  rw [map_mul,Module.End.mul_apply,B.left hπ hb,A.right hπ ha]

theorem intertwines (hσ : IsSmooth σ) (f : π.IntertwiningMap σ) (v : V) :
    f (A.avg hπ v) = A.avg hσ (f v) :=
  normalizedAverage_natural π hπ σ hσ A.H A.compact A.units f v

theorem conjugate (g : G) (h : B.H = A.H.map (MulAut.conj g).toMonoidHom)
    (v : V) : B.avg hπ (π g v) = π g (A.avg hπ v) :=
  (normalizedAverage_conj_of_map_eq π hπ A.H A.compact A.units B.H B.compact B.units g h.symm v).symm

end CompactOpenData
end CuspidalInduction
