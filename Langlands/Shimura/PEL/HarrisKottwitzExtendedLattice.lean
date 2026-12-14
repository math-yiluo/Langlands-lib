import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Extension of a self-dual lattice along a field map -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R k L B V : Type*} [CommRing R] [Field k] [Field L]
    [AddCommGroup B] [Module R B] [Module k B] [AddCommGroup V] [Module L V]
    [Algebra R k] [IsScalarTower R k B]
    (O : Subring L) (f : B →+ V) (Λ : Submodule R B)

/-- The integral span of the image of the original lattice. -/
def extendedLattice : Submodule O V := Submodule.span O (f '' (Λ : Set B))

theorem extendedLattice_mem {x : B} (hx : x ∈ Λ) : f x ∈ extendedLattice O f Λ :=
  Submodule.subset_span ⟨x,hx,rfl⟩

variable (i : k →+* L) (hi : ∀ r : R, i (algebraMap R k r) ∈ O)
    (hf : ∀ (a : k) x, f (a • x) = i a • f x)
    (hfull : Submodule.span L (Set.range f) = ⊤)

include hi hf in
theorem extendedLattice_fg (hΛ : Λ.FG) : (extendedLattice O f Λ).FG := by
  obtain ⟨s,hs⟩ := hΛ
  classical
  refine ⟨s.image f, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    simp only [Finset.coe_image]
    exact Set.image_mono (show (s : Set B) ⊆ Λ by rw [← hs]; exact Submodule.subset_span)
      |>.trans Submodule.subset_span
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← hs] at hx
    refine Submodule.span_induction (p := fun x _ => f x ∈ Submodule.span O
      (↑(s.image f) : Set V)) ?_ ?_ ?_ ?_ hx
    · exact fun y hy => Submodule.subset_span (Finset.mem_image_of_mem f hy)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [← IsScalarTower.algebraMap_smul k r a, hf]
      exact Submodule.smul_mem _ (⟨_,hi r⟩ : O) ha

include hf hfull in
omit [Algebra R k] [IsScalarTower R k B] in
theorem extendedLattice_span (hΛ : Submodule.span k (Λ : Set B) = ⊤) :
    Submodule.span L (extendedLattice O f Λ : Set V) = ⊤ := by
  rw [eq_top_iff, ← hfull, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span k (Λ : Set B) := by rw [hΛ]; trivial
  let N := Submodule.span L (extendedLattice O f Λ : Set V)
  refine Submodule.span_induction (p := fun x _ => f x ∈ N) ?_ ?_ ?_ ?_ hx
  · exact fun y hy => Submodule.subset_span (extendedLattice_mem O f Λ hy)
  · rw [map_zero]; exact N.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]; exact N.add_mem ha hb
  · intro r a _ ha
    rw [hf]; exact N.smul_mem _ ha

variable (ψ : LinearMap.BilinForm k B) (φ : LinearMap.BilinForm L V)
    (hcomp : ∀ x y, φ (f x) (f y) = i (ψ x y))
    (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)

include hi hcomp hdual in
omit [IsScalarTower R k B] in
theorem extendedLattice_integral {x y : V} (hx : x ∈ extendedLattice O f Λ)
    (hy : y ∈ extendedLattice O f Λ) : φ x y ∈ O := by
  refine Submodule.span_induction (p := fun x _ => φ x y ∈ O) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a,ha,rfl⟩
    refine Submodule.span_induction (p := fun y _ => φ (f a) y ∈ O) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b,hb,rfl⟩
      obtain ⟨r,hr⟩ := (hdual a).mp ha b hb
      rw [hcomp, ← hr]; exact hi r
    · rw [map_zero]; exact O.zero_mem
    · intro u v _ _ hu hv
      rw [map_add]; exact O.add_mem hu hv
    · intro r u _ hu
      change φ (f a) ((r : L) • u) ∈ O
      rw [map_smul]; exact O.mul_mem r.prop hu
  · rw [map_zero]; exact O.zero_mem
  · intro u v _ _ hu hv
    rw [map_add]; exact O.add_mem hu hv
  · intro r u _ hu
    change φ ((r : L) • u) y ∈ O
    rw [map_smul]; exact O.mul_mem r.prop hu

variable [IsDomain R] [IsFractionRing R k] [Submodule.IsLattice k Λ]
    [Module.Free R Λ] [FiniteDimensional k B]

include hi hf hfull hcomp hdual in
/-- Self-duality of an alternating lattice survives scalar extension. -/
theorem extendedLattice_selfDual (hψ : ψ.Nondegenerate) (halt : φ.IsAlt) (x : V) :
    x ∈ extendedLattice O f Λ ↔ ∀ y ∈ extendedLattice O f Λ, φ x y ∈ O := by
  refine ⟨fun hx _ hy => extendedLattice_integral O f Λ i hi ψ φ hcomp hdual hx hy, fun hx => ?_⟩
  let b := Module.finBasis R Λ
  let e := b.extendOfIsLattice k
  let d := fun j => (ψ.toDual hψ).symm (e.coord j)
  have hd (j) (y : B) : ψ (d j) y = e.repr y j := by
    change ψ.toDual hψ ((ψ.toDual hψ).symm (e.coord j)) y = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hm (j) : d j ∈ Λ := by
    apply (hdual _).mpr
    intro y hy
    let z : Λ := ⟨y,hy⟩
    have he : y = ∑ l, algebraMap R k (b.repr z l) • e l := by
      change (z : B) = _
      conv_lhs => rw [← b.sum_repr z]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Submodule.coe_smul, IsScalarTower.algebraMap_smul, Module.Basis.extendOfIsLattice_apply]
    refine ⟨b.repr z j, ?_⟩
    rw [hd, he, Module.Basis.repr_sum_self]
  have expand : x = ∑ j, φ (f (d j)) x • f (e j) := by
    have hx' : x ∈ Submodule.span L (Set.range f) := by rw [hfull]; trivial
    refine Submodule.span_induction (p := fun v _ => v = ∑ j, φ (f (d j)) v • f (e j))
      ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨y,rfl⟩
      conv_lhs => rw [← e.sum_repr y, map_sum]
      simp only [hf, hcomp, hd]
    · simp
    · intro u v _ _ hu hv
      simp only [map_add, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
    · intro a u _ hu
      simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hu]
  rw [expand]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hc : φ (f (d j)) x ∈ O := by
    rw [← halt.neg_eq]
    exact O.neg_mem (hx _ (extendedLattice_mem O f Λ (hm j)))
  have he : e j ∈ Λ := by rw [Module.Basis.extendOfIsLattice_apply]; exact (b j).prop
  exact Submodule.smul_mem _ (⟨_,hc⟩ : O) (extendedLattice_mem O f Λ he)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
