import Langlands.Geometry.Building.SU3Regression.ApartmentCharts
import Langlands.Geometry.Building.RankOneVertexChamberCount
import Langlands.Geometry.Building.RankOneBuildingSymmetry

/-! # The quasi-split `SU_3`: chambers through the vertices of the apartment

For a KP building datum `D` of the quasi-split `SU_3` satisfying the group axioms, this module
computes the number of chambers whose closure contains the image of a vertex of the apartment,
in terms of the indices `[U_ψ : U_{ψ+}]` of the filtration of the root group `U_a(F)`. Those
indices are supplied as a hypothesis `hidx`, in the form of KP Lemma 3.2.5: for every relative
root `b` and every affine functional `ψ` with derivative `b`,
`[U_ψ : U_{ψ+}] = q^{e₁ + e₂}`. The first term `e₁` is `0` if `ψ` is not an affine root, `2` if
`ψ` is an affine root, `2b` is a relative root and `E/F` is unramified, and `1` in every other
case where `ψ` is an affine root. The second term `e₂` is `1` exactly when `2b` is a relative
root and `2ψ` is an affine root, and `0` otherwise.

* `su3_ncard_chambers_apartment_vertex_unramified`: if `E/F` is unramified, the vertex with
  coordinate `n` in the chart of an unramified base point has `q³ + 1` chambers if `n` is even
  and `q + 1` otherwise.
* `su3_ncard_chambers_apartment_vertex_ramified`: if `E/F` is ramified, every vertex of the
  apartment has `q + 1` chambers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : ValuationBuildingData G}

/-- An affine function vanishing only at a non-integral coordinate is not an affine root. -/
theorem RankOneChart.not_mem_of_apply_eq (T : AffineRootSystem.RankOneChart B.affineRoots)
    {φ : B.Apartment →ᵃ[ℝ] ℝ} {κ t₀ : ℝ} (hφ : ∀ z, φ z = κ * (T.coord z - t₀))
    (ht : ∀ m : ℤ, t₀ ≠ m) : φ ∉ B.affineRoots := by
  intro hmem
  obtain ⟨s, hs, m, hm⟩ := T.apply_eq φ hmem
  obtain ⟨z, hz⟩ := T.coord_surjective t₀
  obtain ⟨z', hz'⟩ := T.coord_surjective (t₀ + 1)
  have h1 := hm z
  have h2 := hm z'
  rw [hφ, hz] at h1
  rw [hφ, hz'] at h2
  have hκ : κ = s := by nlinarith
  subst hκ
  apply ht m
  have : κ * (t₀ - m) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hs
  · linarith

/-- Two multiples of a nonzero linear form agree only for equal scalars. -/
theorem smul_eq_smul_of_surjective {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V →ₗ[ℝ] ℝ}
    (hf : Function.Surjective f) {k k' : ℝ} (h : k • f = k' • f) : k = k' := by
  obtain ⟨v, hv⟩ := hf 1
  have := congrArg (fun g : V →ₗ[ℝ] ℝ => g v) h
  simpa [hv] using this

/-- The forms of the roots `±a, ±2a` are `±1`, `±2` times the form of `a`; so a root whose form
is `k` times that of `a` is determined by `k`. -/
theorem rootForm_eq_smul_cases {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    (b : relativeRoots B.i) {k : ℝ} (h : rootForm B.i b = k • rootForm B.i ⟨a, ha⟩) :
    ((b : characterLattice B.S) = a ∧ k = 1) ∨ ((b : characterLattice B.S) = -a ∧ k = -1) ∨
      ((b : characterLattice B.S) = 2 • a ∧ k = 2) ∨
      ((b : characterLattice B.S) = -(2 • a) ∧ k = -2) := by
  have hsurj := (B.rootForm_bijective_of_relativeRoots_eq hroots ha).2
  have hbm : (b : characterLattice B.S) ∈
      ({a, -a, 2 • a, -(2 • a)} : Set (characterLattice B.S)) := by
    rw [← hroots]
    exact b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbm
  rcases hbm with hb | hb | hb | hb
  · rw [B.rootForm_of_eq_self ha hb] at h
    exact Or.inl ⟨hb, (smul_eq_smul_of_surjective hsurj h).symm⟩
  · rw [B.rootForm_of_eq_neg ha hb] at h
    exact Or.inr (Or.inl ⟨hb, (smul_eq_smul_of_surjective hsurj h).symm⟩)
  · rw [B.rootForm_of_eq_two_nsmul ha hb] at h
    exact Or.inr (Or.inr (Or.inl ⟨hb, (smul_eq_smul_of_surjective hsurj h).symm⟩))
  · rw [B.rootForm_of_eq_neg_two_nsmul ha hb] at h
    exact Or.inr (Or.inr (Or.inr ⟨hb, (smul_eq_smul_of_surjective hsurj h).symm⟩))

/-- The two vertices of a chamber of the reduced building, in a rank-one chart: a chamber
`g · (k, k + 1)` has the vertices `g · a` and `g · b` with coordinates `k` and `k + 1`. -/
theorem RankOneChart.exists_vertices_of_isChamber (hD : B.SatisfiesApartmentAxioms)
    (T : AffineRootSystem.RankOneChart B.affineRoots) (C : BuildingFacet B)
    (hC : B.IsChamber C.val) :
    ∃ (g : rationalPoints G) (p p' : B.Apartment) (k : ℤ), T.coord p = k ∧ T.coord p' = k + 1 ∧
      {y : B.ReducedBuilding | B.IsVertex y ∧ y ∈ B.buildingFacetClosure C} =
        {g • B.apartmentMap p, g • B.apartmentMap p'} := by
  obtain ⟨g, Ca, ⟨x, hx0, rfl⟩, hCa⟩ := hC
  have hx := (T.forall_apply_ne_zero_iff x).1 hx0
  obtain ⟨p, hp⟩ := T.coord_surjective ⌊T.coord x⌋
  obtain ⟨p', hp'⟩ := T.coord_surjective (⌊T.coord x⌋ + 1)
  refine ⟨g, p, p', ⌊T.coord x⌋, hp, hp', ?_⟩
  have hset : {y : B.ReducedBuilding | B.IsVertex y ∧ y ∈ B.buildingFacetClosure C} =
      B.buildingFacetVertices C := by
    ext y
    exact and_comm
  rw [hset, B.buildingFacetVertices_eq_image hD B.apartmentMap_injective' C g x hCa,
    T.facetClosure_vertices_eq_pair hx hp hp', Set.image_pair]
  rfl

end ValuationBuildingData

/-! ### Building data of `SU_3` -/

section SU3

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- A ramified quadratic extension is not unramified. -/
theorem not_isUnramifiedLocalQuadratic_of_isRamified (h : IsRamifiedLocalQuadratic F E) :
    ¬ IsUnramifiedLocalQuadratic F E := by
  obtain ⟨z, hz⟩ := h
  intro hu
  exact (Int.not_even_iff_odd.2 hz) (hu z)

open scoped Classical in
/-- **Chambers through a vertex of the apartment, unramified case.** Let `E/F` be unramified,
`x₀` an unramified base point and `x` the point with coordinate `n` in the chart
`2 · rootForm a (· -ᵥ x₀)`. Given the root-group indices `hidx` (KP Lemma 3.2.5), the number of
chambers whose closure contains the image of `x` is `q³ + 1` if `n` is even and `q + 1` if `n`
is odd. -/
theorem su3_ncard_chambers_apartment_vertex_unramified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0)))
    (hu : IsUnramifiedLocalQuadratic F E) {a : characterLattice D.base.S}
    (hroots : relativeRoots D.base.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots D.base.i)
    {x₀ : D.base.Apartment} (hx₀ : D.base.IsUnramifiedSU3BasePoint x₀) {x : D.base.Apartment}
    {n : ℤ} (hx : (ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀).coord x = n) :
    {C : BuildingFacet D.base.toValuationBuildingData |
        D.base.IsChamber C.val ∧ D.base.apartmentMap x ∈ D.base.buildingFacetClosure C}.ncard =
      (if Even n then Nat.card 𝓀[F] ^ 3 else Nat.card 𝓀[F]) + 1 := by
  set T := ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀ with hT
  have hcoord : ∀ z, T.coord z = 2 * rootForm D.base.i ⟨a, ha⟩ (z -ᵥ x₀) :=
    ValuationBuildingData.unramifiedSU3Chart_coord hroots ha hx₀
  have hTa : ∀ z z', rootForm D.base.i ⟨a, ha⟩ (z -ᵥ z') = 1 / 2 * (T.coord z - T.coord z') := by
    intro z z'
    rw [hcoord, hcoord, ← vsub_sub_vsub_cancel_right z z' x₀, map_sub]
    ring
  set ψ := D.base.affineOfForm (rootForm D.base.i ⟨a, ha⟩) x 0 with hψdef
  have hψ : ψ.linear = rootForm D.base.i ⟨a, ha⟩ := D.base.affineOfForm_linear _ _ _
  have hψv : ∀ z, ψ z = 1 / 2 * (T.coord z - n) := by
    intro z
    rw [hψdef, ValuationBuildingData.affineOfForm_apply, hTa, hx, add_zero]
  have hψx : ψ x = 0 := by rw [hψv, hx, sub_self, mul_zero]
  have hx₀c : T.coord x₀ = 0 := by rw [hcoord, vsub_self, map_zero, mul_zero]
  have h2a : 2 • a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  have hq : 0 < Nat.card 𝓀[F] := Nat.card_pos
  have hgap : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      D.base.affineRootGroup a (ψ + AffineMap.const ℝ D.base.Apartment r) ≤
        D.base.apartment.affineRootGroupPlus a (ψ + AffineMap.const ℝ D.base.Apartment r) := by
    intro r hr0 hr1
    have hlin : (ψ + AffineMap.const ℝ D.base.Apartment r).linear = rootForm D.base.i ⟨a, ha⟩ := by
      rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, hψ]
    have hnint : ∀ m : ℤ, (n : ℝ) - 2 * r ≠ m := by
      intro m hm
      have h1' : m < n := by
        have : (m : ℝ) < n := by linarith
        exact_mod_cast this
      have h2' : n - 1 < m := by
        have : ((n - 1 : ℤ) : ℝ) < m := by push_cast; linarith
        exact_mod_cast this
      omega
    have hn1 : ψ + AffineMap.const ℝ D.base.Apartment r ∉ D.base.affineRoots :=
      ValuationBuildingData.RankOneChart.not_mem_of_apply_eq T (κ := 1 / 2) (t₀ := n - 2 * r)
        (fun z => by
          simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.coe_const, Function.const_apply,
            hψv]
          ring) hnint
    have hn2 : (2 : ℝ) • (ψ + AffineMap.const ℝ D.base.Apartment r) ∉ D.base.affineRoots :=
      ValuationBuildingData.RankOneChart.not_mem_of_apply_eq T (κ := 1) (t₀ := n - 2 * r)
        (fun z => by
          simp only [AffineMap.coe_smul, Pi.smul_apply, AffineMap.coe_add, Pi.add_apply,
            AffineMap.coe_const, Function.const_apply, smul_eq_mul, hψv]
          ring) hnint
    have h := hidx ⟨a, ha⟩ _ hlin
    rw [ite_eq_right hn1, ite_eq_right (fun h => hn2 h.2), zero_add, pow_zero] at h
    exact Subgroup.relIndex_eq_one.1 h
  have hψmem : ψ ∈ D.base.affineRoots ↔ Even n := by
    rw [hx₀ ψ]
    constructor
    · rintro ⟨b, -, k, hk⟩
      rw [hψv, hx₀c] at hk
      refine ⟨-k, ?_⟩
      have : (n : ℝ) = -k + -k := by linarith
      exact_mod_cast this
    · rintro ⟨j, hj⟩
      refine ⟨⟨a, ha⟩, hψ, -j, ?_⟩
      rw [hψv, hx₀c, hj]
      push_cast
      ring
  have h2ψmem : (2 : ℝ) • ψ ∈ D.base.affineRoots := by
    rw [hx₀ _]
    refine ⟨⟨2 • a, h2a⟩, ?_, -n, ?_⟩
    · rw [AffineMap.smul_linear, hψ,
        ValuationBuildingData.rootForm_of_eq_two_nsmul (B := D.base.toValuationBuildingData) ha
        (b := ⟨2 • a, h2a⟩) rfl]
    · rw [AffineMap.coe_smul, Pi.smul_apply, hψv, hx₀c, smul_eq_mul]
      push_cast
      ring
  have hval : (D.base.apartment.affineRootGroupPlus a ψ).relIndex (D.base.affineRootGroup a ψ) =
      if Even n then Nat.card 𝓀[F] ^ 3 else Nat.card 𝓀[F] := by
    have c2 : 2 • ((⟨a, ha⟩ : relativeRoots D.base.i) : characterLattice D.base.S) ∈
        relativeRoots D.base.i ∧ (2 : ℝ) • ψ ∈ D.base.affineRoots := ⟨h2a, h2ψmem⟩
    have c1 : 2 • ((⟨a, ha⟩ : relativeRoots D.base.i) : characterLattice D.base.S) ∈
        relativeRoots D.base.i ∧ IsUnramifiedLocalQuadratic F E := ⟨h2a, hu⟩
    rw [hidx ⟨a, ha⟩ ψ hψ, ite_eq_left c2, ite_eq_left c1]
    by_cases hn : Even n
    · rw [ite_eq_left (hψmem.2 hn), ite_eq_left hn]
    · rw [ite_eq_right (fun h => hn (hψmem.1 h)), ite_eq_right hn, zero_add, pow_one]
  rw [ParahoricBuildingData.ncard_chambers_apartment_vertex_eq hD.affineRootSystem.apartmentAxioms
    hD.titsSystem hD.iwahoriDecomposition T hroots ha (by norm_num : (0 : ℝ) < 1 / 2) hTa hx ψ hψ
    hψx (by rw [hval]; split_ifs; exacts [pow_ne_zero _ hq.ne', hq.ne']) hgap, hval]

open scoped Classical in
/-- **Chambers through a vertex of the apartment, ramified case.** Let `E/F` be ramified, `x₀`
a ramified base point for `a` and `x` the point with integral coordinate `n` in the chart
`4 · rootForm a (· -ᵥ x₀)`. Given the root-group indices `hidx` (KP Lemma 3.2.5), the number
of chambers whose closure contains the image of `x` is `q + 1`. -/
theorem su3_ncard_chambers_apartment_vertex_ramified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0)))
    (hr : IsRamifiedLocalQuadratic F E) {a : characterLattice D.base.S}
    (hroots : relativeRoots D.base.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots D.base.i)
    {x₀ : D.base.Apartment} (hx₀ : D.base.IsRamifiedSU3BasePoint a x₀) {x : D.base.Apartment}
    {n : ℤ} (hx : (ValuationBuildingData.ramifiedSU3Chart hroots ha hx₀).coord x = n) :
    {C : BuildingFacet D.base.toValuationBuildingData |
        D.base.IsChamber C.val ∧ D.base.apartmentMap x ∈ D.base.buildingFacetClosure C}.ncard =
      Nat.card 𝓀[F] + 1 := by
  set T := ValuationBuildingData.ramifiedSU3Chart hroots ha hx₀ with hT
  have hcoord : ∀ z, T.coord z = 4 * rootForm D.base.i ⟨a, ha⟩ (z -ᵥ x₀) :=
    ValuationBuildingData.ramifiedSU3Chart_coord hroots ha hx₀
  have hTa : ∀ z z', rootForm D.base.i ⟨a, ha⟩ (z -ᵥ z') = 1 / 4 * (T.coord z - T.coord z') := by
    intro z z'
    rw [hcoord, hcoord, ← vsub_sub_vsub_cancel_right z z' x₀, map_sub]
    ring
  set ψ := D.base.affineOfForm (rootForm D.base.i ⟨a, ha⟩) x 0 with hψdef
  have hψ : ψ.linear = rootForm D.base.i ⟨a, ha⟩ := D.base.affineOfForm_linear _ _ _
  have hψv : ∀ z, ψ z = 1 / 4 * (T.coord z - n) := by
    intro z
    rw [hψdef, ValuationBuildingData.affineOfForm_apply, hTa, hx, add_zero]
  have hψx : ψ x = 0 := by rw [hψv, hx, sub_self, mul_zero]
  have hx₀c : T.coord x₀ = 0 := by rw [hcoord, vsub_self, map_zero, mul_zero]
  have h2a : 2 • a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  have hq : 0 < Nat.card 𝓀[F] := Nat.card_pos
  have hsurj := (D.base.toValuationBuildingData.rootForm_bijective_of_relativeRoots_eq hroots ha).2
  have hnu := not_isUnramifiedLocalQuadratic_of_isRamified hr
  have hgap : ∀ r : ℝ, 0 < r → r < 1 / 4 →
      D.base.affineRootGroup a (ψ + AffineMap.const ℝ D.base.Apartment r) ≤
        D.base.apartment.affineRootGroupPlus a (ψ + AffineMap.const ℝ D.base.Apartment r) := by
    intro r hr0 hr1
    have hlin : (ψ + AffineMap.const ℝ D.base.Apartment r).linear = rootForm D.base.i ⟨a, ha⟩ := by
      rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, hψ]
    have hnint : ∀ m : ℤ, (n : ℝ) - 4 * r ≠ m := by
      intro m hm
      have h1' : m < n := by
        have : (m : ℝ) < n := by linarith
        exact_mod_cast this
      have h2' : n - 1 < m := by
        have : ((n - 1 : ℤ) : ℝ) < m := by push_cast; linarith
        exact_mod_cast this
      omega
    have hn1 : ψ + AffineMap.const ℝ D.base.Apartment r ∉ D.base.affineRoots :=
      ValuationBuildingData.RankOneChart.not_mem_of_apply_eq T (κ := 1 / 4) (t₀ := n - 4 * r)
        (fun z => by
          simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.coe_const, Function.const_apply,
            hψv]
          ring) hnint
    have hn2 : (2 : ℝ) • (ψ + AffineMap.const ℝ D.base.Apartment r) ∉ D.base.affineRoots :=
      ValuationBuildingData.RankOneChart.not_mem_of_apply_eq T (κ := 1 / 2) (t₀ := n - 4 * r)
        (fun z => by
          simp only [AffineMap.coe_smul, Pi.smul_apply, AffineMap.coe_add, Pi.add_apply,
            AffineMap.coe_const, Function.const_apply, smul_eq_mul, hψv]
          ring) hnint
    have h := hidx ⟨a, ha⟩ _ hlin
    rw [ite_eq_right hn1, ite_eq_right (fun h => hn2 h.2), zero_add, pow_zero] at h
    exact Subgroup.relIndex_eq_one.1 h
  have hψmem : ψ ∈ D.base.affineRoots ↔ Even n := by
    rw [hx₀ ψ]
    constructor
    · rintro ⟨b, hb, ⟨-, k, hk⟩ | ⟨hb2 | hb2, -⟩⟩
      · rw [hψv, hx₀c] at hk
        refine ⟨-k, ?_⟩
        have : (n : ℝ) = -k + -k := by linarith
        exact_mod_cast this
      · have h1 := D.base.toValuationBuildingData.rootForm_of_eq_two_nsmul ha hb2
        have h3 : (2 : ℝ) • rootForm D.base.i ⟨a, ha⟩ = (1 : ℝ) • rootForm D.base.i ⟨a, ha⟩ := by
          rw [one_smul, ← h1, ← hb, hψ]
        exact absurd (ValuationBuildingData.smul_eq_smul_of_surjective hsurj h3) (by norm_num)
      · have h1 := D.base.toValuationBuildingData.rootForm_of_eq_neg_two_nsmul ha hb2
        have h3 : (-2 : ℝ) • rootForm D.base.i ⟨a, ha⟩ = (1 : ℝ) • rootForm D.base.i ⟨a, ha⟩ := by
          rw [one_smul, ← h1, ← hb, hψ]
        exact absurd (ValuationBuildingData.smul_eq_smul_of_surjective hsurj h3) (by norm_num)
    · rintro ⟨j, hj⟩
      refine ⟨⟨a, ha⟩, hψ, Or.inl ⟨Or.inl rfl, -j, ?_⟩⟩
      rw [hψv, hx₀c, hj]
      push_cast
      ring
  have hlin2 : ((2 : ℝ) • ψ).linear = rootForm D.base.i ⟨2 • a, h2a⟩ := by
    rw [AffineMap.smul_linear, hψ,
      ValuationBuildingData.rootForm_of_eq_two_nsmul (B := D.base.toValuationBuildingData) ha
        (b := ⟨2 • a, h2a⟩) rfl]
  have h2ψv : ((2 : ℝ) • ψ) x₀ = -(n : ℝ) / 2 := by
    rw [AffineMap.coe_smul, Pi.smul_apply, hψv, hx₀c, smul_eq_mul]
    ring
  have h2ψmem : (2 : ℝ) • ψ ∈ D.base.affineRoots ↔ Odd n := by
    rw [hx₀ _]
    constructor
    · rintro ⟨b, hb, ⟨hb1 | hb1, -⟩ | ⟨-, k, hk⟩⟩
      · have h1 := D.base.toValuationBuildingData.rootForm_of_eq_self ha hb1
        rw [← hb, AffineMap.smul_linear, hψ] at h1
        exact absurd (ValuationBuildingData.smul_eq_smul_of_surjective hsurj h1) (by norm_num)
      · have h1 := D.base.toValuationBuildingData.rootForm_of_eq_neg ha hb1
        rw [← hb, AffineMap.smul_linear, hψ] at h1
        exact absurd (ValuationBuildingData.smul_eq_smul_of_surjective hsurj h1) (by norm_num)
      · rw [h2ψv] at hk
        refine ⟨-k - 1, ?_⟩
        have : (n : ℝ) = 2 * (-k - 1) + 1 := by linarith
        exact_mod_cast this
    · rintro ⟨j, hj⟩
      refine ⟨⟨2 • a, h2a⟩, hlin2, Or.inr ⟨Or.inl rfl, -j - 1, ?_⟩⟩
      rw [h2ψv, hj]
      push_cast
      ring
  have hval : (D.base.apartment.affineRootGroupPlus a ψ).relIndex (D.base.affineRootGroup a ψ) =
      Nat.card 𝓀[F] := by
    have c1 : ¬ (2 • ((⟨a, ha⟩ : relativeRoots D.base.i) : characterLattice D.base.S) ∈
        relativeRoots D.base.i ∧ IsUnramifiedLocalQuadratic F E) := fun h => hnu h.2
    rw [hidx ⟨a, ha⟩ ψ hψ, ite_eq_right c1]
    rcases Int.even_or_odd n with hn | hn
    · have c2 : ¬ (2 • ((⟨a, ha⟩ : relativeRoots D.base.i) : characterLattice D.base.S) ∈
          relativeRoots D.base.i ∧ (2 : ℝ) • ψ ∈ D.base.affineRoots) :=
        fun h => (Int.not_odd_iff_even.2 hn) (h2ψmem.1 h.2)
      rw [ite_eq_left (hψmem.2 hn), ite_eq_right c2, add_zero, pow_one]
    · have c2 : 2 • ((⟨a, ha⟩ : relativeRoots D.base.i) : characterLattice D.base.S) ∈
          relativeRoots D.base.i ∧ (2 : ℝ) • ψ ∈ D.base.affineRoots := ⟨h2a, h2ψmem.2 hn⟩
      rw [ite_eq_right (fun h => (Int.not_even_iff_odd.2 hn) (hψmem.1 h)), ite_eq_left c2,
        zero_add, pow_one]
  rw [ParahoricBuildingData.ncard_chambers_apartment_vertex_eq hD.affineRootSystem.apartmentAxioms
    hD.titsSystem hD.iwahoriDecomposition T hroots ha (by norm_num : (0 : ℝ) < 1 / 4) hTa hx ψ hψ
    hψx (by rw [hval]; exact hq.ne') hgap, hval]

/-- A vertex of the reduced building is a translate of an apartment point with integral
coordinate. -/
theorem _root_.Langlands.Geometry.Building.ValuationBuildingData.RankOneChart.exists_vertex_repr
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {B : ValuationBuildingData G} (T : AffineRootSystem.RankOneChart B.affineRoots)
    {y : B.ReducedBuilding} (hy : B.IsVertex y) :
    ∃ (g : rationalPoints G) (x : B.Apartment) (n : ℤ), g • B.apartmentMap x = y ∧ T.coord x = n := by
  obtain ⟨g, x, hgx, hxv⟩ := hy
  obtain ⟨n, hn⟩ := (T.isVertex_iff x).1 hxv
  exact ⟨g, x, n, hgx, hn⟩

open scoped Classical in
/-- **Chambers through a vertex, unramified case.** A vertex `g · x`, with `x` of coordinate
`n` in the chart of an unramified base point, has `q³ + 1` chambers if `n` is even and `q + 1`
otherwise. -/
theorem su3_ncard_chambers_vertex_unramified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0)))
    (hu : IsUnramifiedLocalQuadratic F E) {a : characterLattice D.base.S}
    (hroots : relativeRoots D.base.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots D.base.i)
    {x₀ : D.base.Apartment} (hx₀ : D.base.IsUnramifiedSU3BasePoint x₀)
    {g : rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw)} {x : D.base.Apartment}
    {n : ℤ} (hx : (ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀).coord x = n) :
    {C : BuildingFacet D.base.toValuationBuildingData |
        D.base.IsChamber C.val ∧ g • D.base.apartmentMap x ∈ D.base.buildingFacetClosure C}.ncard =
      (if Even n then Nat.card 𝓀[F] ^ 3 else Nat.card 𝓀[F]) + 1 := by
  rw [ValuationBuildingData.ncard_chambers_smul g (D.base.apartmentMap x)]
  exact su3_ncard_chambers_apartment_vertex_unramified D hD hidx hu hroots ha hx₀ hx

open scoped Classical in
/-- **The orbit of an unramified base point.** For `E/F` unramified, the vertex `g · x`, with
`x` of coordinate `n` in the chart of the unramified base point `x₀`, lies in the `G(F)`-orbit
of the image of `x₀` exactly when `n` is even. Translations of the apartment by `N(F)` move
`x₀` to every point with even coordinate; points with odd coordinate have a different number
of chambers. -/
theorem su3_mem_orbit_iff_unramified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0)))
    (hu : IsUnramifiedLocalQuadratic F E) {a : characterLattice D.base.S}
    (hroots : relativeRoots D.base.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots D.base.i)
    {x₀ : D.base.Apartment} (hx₀ : D.base.IsUnramifiedSU3BasePoint x₀)
    (g : rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw)) {x : D.base.Apartment}
    {n : ℤ} (hx : (ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀).coord x = n) :
    g • D.base.apartmentMap x ∈
        MulAction.orbit (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
          (D.base.apartmentMap x₀) ↔ Even n := by
  set T := ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀ with hT
  have hx₀c : T.coord x₀ = 0 := by
    rw [ValuationBuildingData.unramifiedSU3Chart_coord, vsub_self, map_zero, mul_zero]
  constructor
  · rintro ⟨h, hh⟩
    by_contra hn
    have hq1 : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
    have h1 := su3_ncard_chambers_vertex_unramified D hD hidx hu hroots ha hx₀ (g := g) hx
    have h0 := su3_ncard_chambers_vertex_unramified D hD hidx hu hroots ha hx₀ (g := h) (n := 0)
      (hx₀c.trans (by norm_num))
    change h • D.base.apartmentMap x₀ = g • D.base.apartmentMap x at hh
    rw [hh, h1, ite_eq_right hn] at h0
    rw [ite_eq_left (by decide : Even (0 : ℤ))] at h0
    have h3 : Nat.card 𝓀[F] ^ 3 = Nat.card 𝓀[F] := by omega
    have : Nat.card 𝓀[F] < Nat.card 𝓀[F] ^ 3 := by
      calc Nat.card 𝓀[F] = Nat.card 𝓀[F] ^ 1 := (pow_one _).symm
        _ < Nat.card 𝓀[F] ^ 3 := Nat.pow_lt_pow_right hq1 (by norm_num)
    omega
  · rintro ⟨j, hj⟩
    obtain ⟨t, ht⟩ := ValuationBuildingData.RankOneChart.exists_normalizer_coord_translation
      hD.affineRootSystem.apartmentAxioms T j
    have htx : t • x₀ = x := by
      apply T.coord_injective
      rw [ht, hx₀c, hx, hj]
      push_cast
      ring
    refine ⟨g * (t : rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw)), ?_⟩
    change (g * (t : rationalPoints _)) • D.base.apartmentMap x₀ = g • D.base.apartmentMap x
    rw [mul_smul, D.base.normalizer_smul_apartmentMap, htx]

open scoped Classical in
/-- **Chambers through a vertex, ramified case.** If `E/F` is ramified, every vertex of the
reduced building has `q + 1` chambers. -/
theorem su3_ncard_chambers_vertex_ramified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0)))
    (hr : IsRamifiedLocalQuadratic F E) {y : D.base.ReducedBuilding} (hy : D.base.IsVertex y) :
    {C : BuildingFacet D.base.toValuationBuildingData |
        D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C}.ncard =
      Nat.card 𝓀[F] + 1 := by
  obtain ⟨a, x₀, hroots, hx₀⟩ := (su3AffineRoots F E H w hw D hD).2 hr
  have ha : a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  obtain ⟨g, x, n, rfl, hx⟩ := ValuationBuildingData.RankOneChart.exists_vertex_repr
    (ValuationBuildingData.ramifiedSU3Chart hroots ha hx₀) hy
  rw [ValuationBuildingData.ncard_chambers_smul g (D.base.apartmentMap x)]
  exact su3_ncard_chambers_apartment_vertex_ramified D hD hidx hr hroots ha hx₀ hx

open scoped Classical in
/-- **The reduced building of `SU_3`, given the root-group indices.** For a KP building datum
of the quasi-split `SU_3` satisfying the group axioms and the indices `hidx` of KP
Lemma 3.2.5, the three clauses of `SU3ReducedBuildingStatement` hold: every chamber has two
vertices; for `E/F` unramified and an unramified base point `x₀`, a vertex has `q³ + 1` chambers
if it lies in the `G(F)`-orbit of `x₀` and `q + 1` otherwise, and of the two vertices of a
chamber exactly one lies in that orbit; for `E/F` ramified, every vertex has `q + 1`
chambers. -/
theorem su3_reducedBuilding_of_index
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    (hidx : ∀ (b : relativeRoots D.base.i) (ψ : D.base.Apartment →ᵃ[ℝ] ℝ),
      ψ.linear = rootForm D.base.i b →
        (D.base.apartment.affineRootGroupPlus b ψ).relIndex (D.base.affineRootGroup b ψ) =
          Nat.card 𝓀[F] ^
            ((if ψ ∈ D.base.affineRoots then
                (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                    IsUnramifiedLocalQuadratic F E then 2 else 1)
              else 0) +
             (if 2 • (b : characterLattice D.base.S) ∈ relativeRoots D.base.i ∧
                 (2 : ℝ) • ψ ∈ D.base.affineRoots then 1 else 0))) :
    (∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
        {y : D.base.ReducedBuilding |
          D.base.IsVertex y ∧ y ∈ D.base.buildingFacetClosure C}.ncard = 2) ∧
      (IsUnramifiedLocalQuadratic F E →
        ∀ x₀ : D.base.Apartment, D.base.IsUnramifiedSU3BasePoint x₀ →
          (∀ y : D.base.ReducedBuilding, D.base.IsVertex y →
            (y ∈ MulAction.orbit (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                (D.base.apartmentMap x₀) →
              {C : BuildingFacet D.base.toValuationBuildingData |
                D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C}.ncard =
                Nat.card 𝓀[F] ^ 3 + 1) ∧
            (y ∉ MulAction.orbit (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                (D.base.apartmentMap x₀) →
              {C : BuildingFacet D.base.toValuationBuildingData |
                D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C}.ncard =
                Nat.card 𝓀[F] + 1)) ∧
          ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
            ∀ y y' : D.base.ReducedBuilding, D.base.IsVertex y → D.base.IsVertex y' →
              y ∈ D.base.buildingFacetClosure C → y' ∈ D.base.buildingFacetClosure C → y ≠ y' →
                (y ∈ MulAction.orbit
                    (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                    (D.base.apartmentMap x₀) ↔
                  y' ∉ MulAction.orbit
                    (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
                    (D.base.apartmentMap x₀))) ∧
      (IsRamifiedLocalQuadratic F E →
        ∀ y : D.base.ReducedBuilding, D.base.IsVertex y →
          {C : BuildingFacet D.base.toValuationBuildingData |
            D.base.IsChamber C.val ∧ y ∈ D.base.buildingFacetClosure C}.ncard =
            Nat.card 𝓀[F] + 1) := by
  refine ⟨fun C hC => su3_ncard_vertices_of_isChamber D hD C hC, fun hu x₀ hx₀ => ?_,
    fun hr y hy => su3_ncard_chambers_vertex_ramified D hD hidx hr hy⟩
  obtain ⟨-, ⟨a, hroots, -⟩, -⟩ := su3RelativeRoots F E H w hw D hD
  have ha : a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  set T := ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀ with hT
  refine ⟨fun y hy => ?_, fun C hC y y' hy hy' hyC hy'C hne => ?_⟩
  · obtain ⟨g, x, n, rfl, hx⟩ := ValuationBuildingData.RankOneChart.exists_vertex_repr T hy
    have horb := su3_mem_orbit_iff_unramified D hD hidx hu hroots ha hx₀ g hx
    have hcnt := su3_ncard_chambers_vertex_unramified D hD hidx hu hroots ha hx₀ (g := g) hx
    refine ⟨fun hin => ?_, fun hout => ?_⟩
    · rw [hcnt, ite_eq_left (horb.1 hin)]
    · rw [hcnt, ite_eq_right (fun h => hout (horb.2 h))]
  · obtain ⟨g, p, p', k, hp, hp', hset⟩ :=
      ValuationBuildingData.RankOneChart.exists_vertices_of_isChamber
        hD.affineRootSystem.apartmentAxioms T C hC
    have hyS : y ∈ {y : D.base.ReducedBuilding | D.base.IsVertex y ∧
        y ∈ D.base.buildingFacetClosure C} := ⟨hy, hyC⟩
    have hy'S : y' ∈ {y : D.base.ReducedBuilding | D.base.IsVertex y ∧
        y ∈ D.base.buildingFacetClosure C} := ⟨hy', hy'C⟩
    rw [hset] at hyS hy'S
    have horb1 := su3_mem_orbit_iff_unramified D hD hidx hu hroots ha hx₀ g hp
    have horb2 := su3_mem_orbit_iff_unramified D hD hidx hu hroots ha hx₀ g (n := k + 1)
      (by rw [hp']; push_cast; ring)
    have hpar : Even (k + 1) ↔ ¬ Even k := Int.even_add_one
    rcases hyS with rfl | rfl <;> rcases hy'S with rfl | rfl
    · exact absurd rfl hne
    · rw [horb1, horb2]
      tauto
    · rw [horb1, horb2]
      tauto
    · exact absurd rfl hne

end SU3

end Langlands.Geometry.Building
