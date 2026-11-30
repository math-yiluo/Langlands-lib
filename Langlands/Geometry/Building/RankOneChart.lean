import Langlands.Geometry.Building.BuildingFacetVertices
import Langlands.Geometry.Building.GenericApartmentInjection

/-! # Rank-one charts of apartments

A rank-one chart of a set `Ψ` of affine functions on a real affine space `A` is a bijective
affine coordinate `coord : A → ℝ` such that every `ψ ∈ Ψ` has the form `s · (coord − m)` with
`s ≠ 0` and `m ∈ ℤ`, and every integer `m` is the zero of some `ψ ∈ Ψ`. The root hyperplanes are
then the points with integral coordinate, and the facets of `Ψ` are these points and the open
intervals between consecutive integers.

* `AffineRootSystem.RankOneChart Ψ`: the structure.
* `RankOneChart.isVertex_iff`: the vertices are the points with integral coordinate.
* `RankOneChart.mem_facet_iff`, `RankOneChart.mem_facetClosure_iff`: the facet and the closed
  facet of a point with non-integral coordinate `t` are the points with coordinate in
  `(⌊t⌋, ⌊t⌋ + 1)` and `[⌊t⌋, ⌊t⌋ + 1]`.
* `RankOneChart.isChamber_iff`: the chambers are the preimages of the intervals `(n, n + 1)`.
* `RankOneChart.facetClosure_vertices_eq_pair`: the vertices in the closure of a chamber are
  its two end points.
* `ValuationBuildingData.RankOneChart.ncard_vertices_of_isChamber`: for valuation building
  data whose affine roots carry a rank-one chart, every chamber of the reduced building has
  exactly two vertices in its closure.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-! ### Signs of differences with integers -/

namespace RankOneChartReal

/-- For `s ≠ 0`, multiplying by `s` preserves equality of signs. -/
theorem sign_mul_eq_sign_mul_iff {s a b : ℝ} (hs : s ≠ 0) :
    SignType.sign (s * a) = SignType.sign (s * b) ↔ SignType.sign a = SignType.sign b := by
  rw [sign_mul, sign_mul]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [sign_neg h]
    constructor
    · intro e
      have := congrArg (fun t : SignType => -t) e
      simpa using this
    · intro e
      rw [e]
  · rw [sign_pos h, one_mul, one_mul]

/-- For `s ≠ 0`, `s * a` has sign zero exactly when `a` has. -/
theorem sign_mul_eq_zero_iff {s a : ℝ} (hs : s ≠ 0) :
    SignType.sign (s * a) = 0 ↔ SignType.sign a = 0 := by
  rw [sign_eq_zero_iff, sign_eq_zero_iff, mul_eq_zero]
  simp [hs]

/-- Two reals in the same open interval `(n, n + 1)` have the same sign profile with respect
to the integers. -/
theorem sign_sub_eq_of_mem_Ioo {u v : ℝ} {n : ℤ} (hu : (n : ℝ) < u ∧ u < n + 1)
    (hv : (n : ℝ) < v ∧ v < n + 1) (m : ℤ) :
    SignType.sign (u - m) = SignType.sign (v - m) := by
  rcases le_or_gt m n with h | h
  · have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    rw [sign_pos (by linarith), sign_pos (by linarith)]
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [sign_neg (by linarith), sign_neg (by linarith)]

/-- A real whose sign profile with respect to the integers is that of a non-integral real `u`
lies in `(⌊u⌋, ⌊u⌋ + 1)`. -/
theorem mem_Ioo_floor_of_sign_sub_eq {u v : ℝ} (hu : ∀ n : ℤ, u ≠ n)
    (h : ∀ m : ℤ, SignType.sign (u - m) = SignType.sign (v - m)) :
    (⌊u⌋ : ℝ) < v ∧ v < ⌊u⌋ + 1 := by
  have h1 : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le _) (fun e => hu _ e.symm)
  have h2 : u < ⌊u⌋ + 1 := Int.lt_floor_add_one _
  have e1 := h ⌊u⌋
  have e2 := h (⌊u⌋ + 1)
  rw [sign_pos (by linarith)] at e1
  rw [Int.cast_add, Int.cast_one, sign_neg (by linarith)] at e2
  exact ⟨by linarith [sign_eq_one_iff.1 e1.symm], by linarith [sign_eq_neg_one_iff.1 e2.symm]⟩

end RankOneChartReal

open RankOneChartReal

namespace AffineRootSystem

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

/-- A rank-one chart of a set `Ψ` of affine functions on `A`: a bijective affine coordinate
`coord : A → ℝ` such that every `ψ ∈ Ψ` is `s · (coord − m)` for some real `s ≠ 0` and integer
`m`, and every integer `m` is the zero of such a `ψ ∈ Ψ`. -/
structure RankOneChart (Ψ : Set (A →ᵃ[ℝ] ℝ)) where
  /-- The coordinate. -/
  coord : A →ᵃ[ℝ] ℝ
  coord_bijective : Function.Bijective coord
  /-- Every affine function of `Ψ` vanishes at an integral coordinate. -/
  apply_eq : ∀ ψ ∈ Ψ, ∃ s : ℝ, s ≠ 0 ∧ ∃ m : ℤ, ∀ z, ψ z = s * (coord z - m)
  /-- Every integral coordinate is the zero of an affine function of `Ψ`. -/
  exists_apply_eq : ∀ m : ℤ, ∃ ψ ∈ Ψ, ∃ s : ℝ, s ≠ 0 ∧ ∀ z, ψ z = s * (coord z - m)

namespace RankOneChart

variable {Ψ : Set (A →ᵃ[ℝ] ℝ)} (T : RankOneChart Ψ)

theorem coord_injective : Function.Injective T.coord := T.coord_bijective.1

theorem coord_surjective : Function.Surjective T.coord := T.coord_bijective.2

/-- A point lies on no root hyperplane exactly when its coordinate is not an integer. -/
theorem forall_apply_ne_zero_iff (x : A) :
    (∀ ψ ∈ Ψ, ψ x ≠ 0) ↔ ∀ n : ℤ, T.coord x ≠ n := by
  constructor
  · intro h n hn
    obtain ⟨ψ, hψ, s, -, hψv⟩ := T.exists_apply_eq n
    exact h ψ hψ (by rw [hψv, hn, sub_self, mul_zero])
  · intro h ψ hψ hψx
    obtain ⟨s, hs, m, hm⟩ := T.apply_eq ψ hψ
    rw [hm, mul_eq_zero] at hψx
    rcases hψx with h0 | h0
    · exact hs h0
    · exact h m (sub_eq_zero.1 h0)

/-- The facet relation in coordinates: equality of the sign profiles with respect to the
integers. -/
theorem facetRel_iff (x y : A) :
    facetRel Ψ x y ↔
      ∀ m : ℤ, SignType.sign (T.coord x - m) = SignType.sign (T.coord y - m) := by
  constructor
  · intro h m
    obtain ⟨ψ, hψ, s, hs, hψv⟩ := T.exists_apply_eq m
    have := h ψ hψ
    rwa [hψv, hψv, sign_mul_eq_sign_mul_iff hs] at this
  · intro h ψ hψ
    obtain ⟨s, hs, m, hm⟩ := T.apply_eq ψ hψ
    rw [hm, hm, sign_mul_eq_sign_mul_iff hs]
    exact h m

/-- The closed facet in coordinates. -/
theorem mem_facetClosure_iff' (x y : A) :
    y ∈ facetClosure Ψ x ↔ ∀ m : ℤ, SignType.sign (T.coord y - m) = 0 ∨
      SignType.sign (T.coord y - m) = SignType.sign (T.coord x - m) := by
  constructor
  · intro h m
    obtain ⟨ψ, hψ, s, hs, hψv⟩ := T.exists_apply_eq m
    have := h ψ hψ
    rwa [hψv, hψv, sign_mul_eq_zero_iff hs, sign_mul_eq_sign_mul_iff hs] at this
  · intro h ψ hψ
    obtain ⟨s, hs, m, hm⟩ := T.apply_eq ψ hψ
    rw [hm, hm, sign_mul_eq_zero_iff hs, sign_mul_eq_sign_mul_iff hs]
    exact h m

/-- The facet of a point with integral coordinate is the point itself. -/
theorem facet_eq_singleton {z : A} {n : ℤ} (hz : T.coord z = n) : facet Ψ z = {z} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have h := ((T.facetRel_iff z y).1 hy) n
    rw [hz, sub_self, sign_zero] at h
    exact T.coord_injective ((sub_eq_zero.1 (sign_eq_zero_iff.1 h.symm)).trans hz.symm)
  · rintro rfl
    exact mem_facet_self Ψ y

/-- The facet of a point `x` with non-integral coordinate `t` consists of the points with
coordinate in `(⌊t⌋, ⌊t⌋ + 1)`. -/
theorem mem_facet_iff {x : A} (hx : ∀ n : ℤ, T.coord x ≠ n) (y : A) :
    y ∈ facet Ψ x ↔ (⌊T.coord x⌋ : ℝ) < T.coord y ∧ T.coord y < ⌊T.coord x⌋ + 1 := by
  constructor
  · intro hy
    exact mem_Ioo_floor_of_sign_sub_eq hx ((T.facetRel_iff x y).1 hy)
  · intro hy
    refine (T.facetRel_iff x y).2 (sign_sub_eq_of_mem_Ioo ⟨?_, ?_⟩ hy)
    · exact lt_of_le_of_ne (Int.floor_le _) (fun e => hx _ e.symm)
    · exact Int.lt_floor_add_one _

/-- The vertices are exactly the points with integral coordinate. -/
theorem isVertex_iff (z : A) : IsVertex Ψ z ↔ ∃ n : ℤ, T.coord z = n := by
  constructor
  · intro hz
    by_contra hne
    push Not at hne
    set n := ⌊T.coord z⌋
    have h1 : (n : ℝ) < T.coord z := lt_of_le_of_ne (Int.floor_le _) (fun e => hne _ e.symm)
    have h2 : T.coord z < n + 1 := Int.lt_floor_add_one _
    obtain ⟨y, hy⟩ := T.coord_surjective ((n + T.coord z) / 2)
    have hyf : y ∈ facet Ψ z := (T.mem_facet_iff hne y).2 ⟨by rw [hy]; linarith,
      by rw [hy]; linarith⟩
    rw [hz, Set.mem_singleton_iff] at hyf
    rw [hyf] at hy
    linarith
  · rintro ⟨n, hn⟩
    exact T.facet_eq_singleton hn

/-- The closed facet of a point with integral coordinate is the point itself. -/
theorem facetClosure_eq_singleton {z : A} {n : ℤ} (hz : T.coord z = n) :
    facetClosure Ψ z = {z} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have h := (T.mem_facetClosure_iff' z y).1 hy n
    rw [hz, sub_self, sign_zero, or_self] at h
    exact T.coord_injective ((sub_eq_zero.1 (sign_eq_zero_iff.1 h)).trans hz.symm)
  · rintro rfl
    exact mem_facetClosure_self Ψ y

/-- The closed facet of a point `x` with non-integral coordinate `t` consists of the points
with coordinate in `[⌊t⌋, ⌊t⌋ + 1]`. -/
theorem mem_facetClosure_iff {x : A} (hx : ∀ n : ℤ, T.coord x ≠ n) (y : A) :
    y ∈ facetClosure Ψ x ↔ (⌊T.coord x⌋ : ℝ) ≤ T.coord y ∧ T.coord y ≤ ⌊T.coord x⌋ + 1 := by
  have h1 : (⌊T.coord x⌋ : ℝ) < T.coord x :=
    lt_of_le_of_ne (Int.floor_le _) (fun e => hx _ e.symm)
  have h2 : T.coord x < ⌊T.coord x⌋ + 1 := Int.lt_floor_add_one _
  rw [T.mem_facetClosure_iff']
  constructor
  · intro h
    constructor
    · rcases h ⌊T.coord x⌋ with e | e
      · linarith [sign_eq_zero_iff.1 e]
      · rw [sign_pos (show (0 : ℝ) < T.coord x - ⌊T.coord x⌋ by linarith)] at e
        linarith [sign_eq_one_iff.1 e]
    · rcases h (⌊T.coord x⌋ + 1) with e | e
      · push_cast at e
        linarith [sign_eq_zero_iff.1 e]
      · push_cast at e
        rw [sign_neg (show T.coord x - (⌊T.coord x⌋ + 1) < 0 by linarith)] at e
        linarith [sign_eq_neg_one_iff.1 e]
  · rintro ⟨hy1, hy2⟩ m
    rcases le_or_gt m ⌊T.coord x⌋ with h | h
    · have h' : (m : ℝ) ≤ ⌊T.coord x⌋ := by exact_mod_cast h
      rw [sign_pos (show (0 : ℝ) < T.coord x - m by linarith)]
      rcases eq_or_lt_of_le (show (m : ℝ) ≤ T.coord y by linarith) with e | e
      · left
        rw [← e, sub_self, sign_zero]
      · right
        exact sign_pos (by linarith)
    · have h' : (⌊T.coord x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [sign_neg (show T.coord x - m < 0 by linarith)]
      rcases eq_or_lt_of_le (show T.coord y ≤ m by linarith) with e | e
      · left
        rw [e, sub_self, sign_zero]
      · right
        exact sign_neg (by linarith)

/-- The chambers are exactly the preimages of the open intervals `(n, n + 1)`. -/
theorem isChamber_iff (C : Set A) :
    IsChamber Ψ C ↔ ∃ n : ℤ, C = T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1) := by
  constructor
  · rintro ⟨x, hx0, rfl⟩
    have hx := (T.forall_apply_ne_zero_iff x).1 hx0
    refine ⟨⌊T.coord x⌋, ?_⟩
    ext y
    rw [T.mem_facet_iff hx]
    rfl
  · rintro ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := T.coord_surjective (n + 1 / 2)
    have hfl : ⌊T.coord x⌋ = n := by
      rw [Int.floor_eq_iff, hx]
      constructor <;> linarith
    have hnx : ∀ m : ℤ, T.coord x ≠ m := by
      intro m hm
      rw [hx] at hm
      have h1 : n < m := by
        have : (n : ℝ) < m := by linarith
        exact_mod_cast this
      have h2 : m < n + 1 := by
        have : (m : ℝ) < n + 1 := by linarith
        exact_mod_cast this
      omega
    refine ⟨x, (T.forall_apply_ne_zero_iff x).2 hnx, ?_⟩
    ext y
    rw [T.mem_facet_iff hnx, hfl]
    rfl

include T in
/-- Every facet is a vertex or a chamber. -/
theorem isFacet_iff (Fa : Set A) :
    IsFacet Ψ Fa ↔ (∃ z, IsVertex Ψ z ∧ Fa = {z}) ∨ IsChamber Ψ Fa := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ∃ n : ℤ, T.coord x = n
    · obtain ⟨n, hn⟩ := hx
      exact Or.inl ⟨x, (T.isVertex_iff x).2 ⟨n, hn⟩, T.facet_eq_singleton hn⟩
    · push Not at hx
      exact Or.inr ⟨x, (T.forall_apply_ne_zero_iff x).2 hx, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | h)
    · exact ⟨z, hz⟩
    · exact h.isFacet

/-- The vertices in the closure of the facet of a point `x` with non-integral coordinate `t`
are the points with coordinates `⌊t⌋` and `⌊t⌋ + 1`. -/
theorem facetClosure_vertices_eq_pair {x : A} (hx : ∀ n : ℤ, T.coord x ≠ n)
    {a b : A} (ha : T.coord a = ⌊T.coord x⌋) (hb : T.coord b = ⌊T.coord x⌋ + 1) :
    {q | q ∈ facetClosure Ψ x ∧ IsVertex Ψ q} = {a, b} := by
  ext q
  rw [Set.mem_ofPred_eq, T.mem_facetClosure_iff hx, T.isVertex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← T.coord_injective.eq_iff, ← T.coord_injective.eq_iff, ha, hb]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, hk⟩
    rw [hk] at h1 h2 ⊢
    have h1' : ⌊T.coord x⌋ ≤ k := by exact_mod_cast h1
    have h2' : k ≤ ⌊T.coord x⌋ + 1 := by exact_mod_cast h2
    rcases (show k = ⌊T.coord x⌋ ∨ k = ⌊T.coord x⌋ + 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · right
      push_cast
      rfl
  · rintro (h | h)
    · exact ⟨⟨h.ge, by rw [h]; linarith⟩, _, h⟩
    · exact ⟨⟨by rw [h]; linarith, h.le⟩, ⌊T.coord x⌋ + 1, by rw [h]; push_cast; rfl⟩

end RankOneChart

end AffineRootSystem

/-! ### Chambers of the reduced building -/

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : ValuationBuildingData G)

theorem apartmentMap_injective' : Function.Injective B.apartmentMap :=
  B.apartment.apartmentMap_injective B.isConnectedReductive B.isMaximalSplitTorus

variable {B}

/-- **Chambers have two vertices.** If the affine roots of valuation building data satisfying
the apartment axioms carry a rank-one chart, every chamber of the reduced building has exactly
two vertices in its closure. -/
theorem RankOneChart.ncard_vertices_of_isChamber (hD : B.SatisfiesApartmentAxioms)
    (T : AffineRootSystem.RankOneChart B.affineRoots) (C : BuildingFacet B)
    (hC : B.IsChamber C.val) :
    {y : B.ReducedBuilding | B.IsVertex y ∧ y ∈ B.buildingFacetClosure C}.ncard = 2 := by
  obtain ⟨g, Ca, ⟨x, hx0, rfl⟩, hCa⟩ := hC
  have hx := (T.forall_apply_ne_zero_iff x).1 hx0
  obtain ⟨a, ha⟩ := T.coord_surjective ⌊T.coord x⌋
  obtain ⟨b, hb⟩ := T.coord_surjective (⌊T.coord x⌋ + 1)
  have hset : {y : B.ReducedBuilding | B.IsVertex y ∧ y ∈ B.buildingFacetClosure C} =
      B.buildingFacetVertices C := by
    ext y
    exact and_comm
  rw [hset, B.buildingFacetVertices_eq_image hD B.apartmentMap_injective' C g x hCa,
    T.facetClosure_vertices_eq_pair hx ha hb, Set.image_pair]
  have hab : a ≠ b := by
    intro e
    rw [e, hb] at ha
    linarith
  exact Set.ncard_pair ((B.translatedApartmentMap_injective B.apartmentMap_injective' g).ne hab)

end ValuationBuildingData

end Langlands.Geometry.Building
