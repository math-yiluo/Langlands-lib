import Langlands.Global.AdelicLocalDensity
import Langlands.Global.AdelicOpenIwasawaCompact
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Finite components of open adelic images -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
  (f : G ⟶ H)

/-- The range of an open adelic homomorphism, as an open subgroup. -/
def openImage (hopen : IsOpenMap (map F G H f)) : OpenSubgroup (AdelicGroupPoints F H) where
  toSubgroup := (map F G H f).range
  isOpen' := by
    change IsOpen (Set.range (map F G H f))
    rw [← Set.image_univ]
    exact hopen _ isOpen_univ

/-- An open adelic homomorphism that is surjective at each finite place has
every finite adelic point in its image. -/
theorem ofFinite_mem_range_of_isOpenMap (hopen : IsOpenMap (map F G H f))
    (hfinite : ∀ v : FinitePlace F,
      Function.Surjective (G.affinePointsTarget f (placeCompletion F (.inr v))))
    (y : FiniteAdelicGroupPoints F H) :
    ofFinite F H y ∈ (map F G H f).range := by
  classical
  have hclosed : IsClosed ((map F G H f).range : Set (AdelicGroupPoints F H)) :=
    (openImage F G f hopen).isClosed
  let x := ofFinite F H y
  refine hclosed.mem_of_tendsto (tendsto_truncate F H x) (Eventually.of_forall ?_)
  intro S
  choose z hz using fun v : FinitePlace F => hfinite v (atPlace F H (.inr v) x)
  let t (i : Place F) : PlaceGroupPoints F G i :=
    if i ∈ S then
      match i with
      | .inl _ => 1
      | .inr v => z v
    else 1
  have ht : ∀ᶠ i in cofinite, t i = 1 :=
    S.eventually_cofinite_notMem.mono fun i hi => ite_eq_right hi
  obtain ⟨b, hb⟩ := exists_atPlace_eq_of_eventually_one F G t ht
  refine ⟨b, ext_atPlace F H ?_⟩
  intro i
  change atPlace F H i (map F G H f b) = atPlace F H i (truncate F H S x)
  rw [atPlace_map, hb, atPlace_truncate]
  by_cases hi : i ∈ S
  · cases i with
    | inl w =>
      simp only [t, ite_eq_left hi, map_one]
      change 1 = atInfinitePlace F H w (ofFinite F H y)
      rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]
    | inr v => simpa only [t, ite_eq_left hi] using hz v
  · simp only [t, ite_eq_right hi, map_one]

/-- For an open adelic homomorphism surjective at all finite places, meeting the
rational cosets at infinity suffices to meet the rational cosets adelically. -/
theorem exists_mul_map_inv_mem_rationalSubgroup (hopen : IsOpenMap (map F G H f))
    (hfinite : ∀ v : FinitePlace F,
      Function.Surjective (G.affinePointsTarget f (placeCompletion F (.inr v))))
    (hinfinite : ∀ a : InfiniteAdelicGroupPoints F H, ∃ d : RationalGroupPoints F H,
      ∃ b : InfiniteAdelicGroupPoints F G,
        a = infinite F H (rational F H d) *
          G.affinePointsTarget f (CommAlgCat.of F (InfiniteAdeleRing F)) b)
    (y : AdelicGroupPoints F H) :
    ∃ b : AdelicGroupPoints F G, y * (map F G H f b)⁻¹ ∈ rationalSubgroup F H := by
  let q := map F G H f
  obtain ⟨d, b, hb⟩ := hinfinite (infinite F H y)
  let r := (rational F H d * q (ofInfinite F G b))⁻¹ * y
  have hr : infinite F H r = 1 := by
    simp only [r, q, map_mul, map_inv, map_ofInfinite, infinite_ofInfinite, hb, inv_mul_cancel]
  have hr' : ofFinite F H (finite F H r) = r := by
    apply (split F H).injective
    simp only [split_apply, infinite_ofFinite, finite_ofFinite, hr]
  obtain ⟨z, hz⟩ := ofFinite_mem_range_of_isOpenMap F G f hopen hfinite (finite F H r)
  refine ⟨ofInfinite F G b * z, ⟨d, ?_⟩⟩
  change rational F H d = y * (q (ofInfinite F G b * z))⁻¹
  have hqr : q z = r := hz.trans hr'
  rw [map_mul, hqr]
  simp only [r, mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end Langlands.Global.AdelicGroupPoints
