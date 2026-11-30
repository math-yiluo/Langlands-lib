import Langlands.Geometry.Building.RankOneIwahoriIndex

/-! # Chambers through a vertex of a rank-one building

For parahoric building data whose relative roots are `{a, -a, 2a, -2a}`, whose affine roots
carry a rank-one chart in which `a` increases, and which satisfy KP Axioms 4.1.9 (Tits system)
and 4.1.16 (Iwahori decomposition), the number of chambers whose closure contains the image of
an apartment vertex `x` is `[U_ψ : U_{ψ+}] + 1`, where `ψ` is the affine functional with
derivative `a` vanishing at `x` (`ncard_chambers_apartment_vertex_eq`). Here the chart
coordinate `n` of `x` is an integer and `rootForm a (z -ᵥ z') = c · (coord z - coord z')` with
`c > 0`. The hypotheses on the root groups are that this index is finite and that the
filtration of `U_a(F)` has no jump at `ψ + r` for `0 < r < c`; the wall of `ψ + r` has
coordinate `n - r / c`, so these are the walls strictly between `x` and the neighbouring vertex
of coordinate `n - 1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Group Langlands.Group.TitsSystem Langlands.Group.RelativeWeyl
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

/-- **No jump between two values.** Let `ψ` have derivative `a` and let `c > 0`. If the
filtration of `U_a(F)` has no jump at `ψ + r` for `0 < r < c`, then `U_{ψ+c} = U_{ψ+}`. -/
theorem affineRootGroup_add_const_eq_plus {α : relativeRoots P.i} {ψ : P.Apartment →ᵃ[ℝ] ℝ}
    (hψ : ψ.linear = rootForm P.i α) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ r : ℝ, 0 < r → r < c →
      P.affineRootGroup α (ψ + AffineMap.const ℝ P.Apartment r) ≤
        P.apartment.affineRootGroupPlus α (ψ + AffineMap.const ℝ P.Apartment r)) :
    P.affineRootGroup α (ψ + AffineMap.const ℝ P.Apartment c) =
      P.apartment.affineRootGroupPlus α ψ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty P.Apartment)
  have hlin : ∀ r : ℝ, (ψ + AffineMap.const ℝ P.Apartment r).linear = rootForm P.i α := by
    intro r
    rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, hψ]
  have happ : ∀ r : ℝ, (ψ + AffineMap.const ℝ P.Apartment r) x = ψ x + r := fun r => rfl
  apply le_antisymm
  · intro u hu
    exact P.apartment.mem_affineRootGroupPlus.2 ⟨c, hc, hu⟩
  · intro u hu
    rw [P.apartment.mem_affineRootGroupPlus_iff hψ x] at hu
    obtain ⟨hU, hlt⟩ := hu
    show u ∈ P.apartment.affineRootGroup α (ψ + AffineMap.const ℝ P.Apartment c)
    rw [P.apartment.mem_affineRootGroup_iff (hlin c) x, happ]
    refine ⟨hU, ?_⟩
    induction h : x.val.1 α u using WithTop.recTopCoe with
    | top => exact le_top
    | coe v =>
      rw [h] at hlt
      have hlt' : ψ x < v := WithTop.coe_lt_coe.1 hlt
      by_contra hcon
      have hcon' : v < ψ x + c := by
        rw [WithTop.coe_le_coe] at hcon
        push Not at hcon
        exact hcon
      have hmem : u ∈ P.apartment.affineRootGroup α
          (ψ + AffineMap.const ℝ P.Apartment (v - ψ x)) := by
        rw [P.apartment.mem_affineRootGroup_iff (hlin _) x, happ]
        refine ⟨hU, ?_⟩
        rw [h]
        exact WithTop.coe_le_coe.2 (by linarith)
      have hplus := hgap (v - ψ x) (by linarith) (by linarith) hmem
      rw [P.apartment.mem_affineRootGroupPlus_iff (hlin _) x, happ, h] at hplus
      have := WithTop.coe_lt_coe.1 hplus.2
      linarith

/-- A cocharacter that is generic and positive on a given root. -/
theorem exists_isGenericCocharacter_pos {a : characterLattice P.S} (ha : a ∈ relativeRoots P.i) :
    ∃ ν : cocharacterLattice P.S, IsGenericCocharacter P.i ν ∧ 0 < latticePairing P.S a ν := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν₀, hν₀⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  rcases lt_or_gt_of_ne (hν₀ a ha) with h | h
  · refine ⟨-ν₀, fun α hα => ?_, ?_⟩
    · rw [map_neg]
      exact neg_ne_zero.2 (hν₀ α hα)
    · rw [map_neg]
      omega
  · exact ⟨ν₀, hν₀, h⟩

/-- **Chambers through a vertex, rank one.** Let the relative roots be `{a, -a, 2a, -2a}`, `T` a
rank-one chart with `rootForm a (z -ᵥ z') = c · (coord z - coord z')` for some `c > 0`, `x` a
point with integral coordinate `n`, and `ψ` the functional with derivative `a` vanishing at `x`.
Under the apartment axioms and KP Axioms 4.1.9 and 4.1.16, if `[U_ψ : U_{ψ+}]` is finite and
the filtration of `U_a(F)` has no jump at `ψ + r` for `0 < r < c`, then the number of chambers
whose closure contains the image of `x` is `[U_ψ : U_{ψ+}] + 1`. -/
theorem ncard_chambers_apartment_vertex_eq
    (hD : P.toValuationBuildingData.SatisfiesApartmentAxioms)
    (hTits : P.HasTitsSystem) (hIw : P.HasIwahoriDecomposition)
    (T : AffineRootSystem.RankOneChart P.affineRoots) {a : characterLattice P.S}
    (hroots : relativeRoots P.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots P.i)
    {c : ℝ} (hc : 0 < c)
    (hTa : ∀ z z', rootForm P.i ⟨a, ha⟩ (z -ᵥ z') = c * (T.coord z - T.coord z'))
    {n : ℤ} {x : P.Apartment} (hx : T.coord x = n)
    (ψ : P.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm P.i ⟨a, ha⟩) (hψx : ψ x = 0)
    (hfin : (P.apartment.affineRootGroupPlus a ψ).relIndex (P.affineRootGroup a ψ) ≠ 0)
    (hgap : ∀ r : ℝ, 0 < r → r < c →
      P.affineRootGroup a (ψ + AffineMap.const ℝ P.Apartment r) ≤
        P.apartment.affineRootGroupPlus a (ψ + AffineMap.const ℝ P.Apartment r)) :
    {C : BuildingFacet P.toValuationBuildingData |
        P.IsChamber C.val ∧ P.apartmentMap x ∈ P.buildingFacetClosure C}.ncard =
      (P.apartment.affineRootGroupPlus a ψ).relIndex (P.affineRootGroup a ψ) + 1 := by
  classical
  set Ca := T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1) with hCa
  set Ca' := T.coord ⁻¹' Set.Ioo ((n : ℝ) - 1) n with hCa'
  have hCaC : AffineRootSystem.IsChamber P.affineRoots Ca := (T.isChamber_iff Ca).2 ⟨n, rfl⟩
  have hCa'C : AffineRootSystem.IsChamber P.affineRoots Ca' :=
    (T.isChamber_iff Ca').2 ⟨n - 1, by rw [hCa']; push_cast; ring_nf⟩
  obtain ⟨W, _, π, Sgen, hT⟩ := hTits Ca hCaC
  obtain ⟨m, hmx, hmI, hcount⟩ := hT.ncard_chambers_apartment_vertex hD T rfl (Or.inl hx)
  have hsm := hT.smul_eq_left_neighbor hD T rfl hx m hmx hmI
  have hconj : conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca) =
      P.zeroStabilizerIn (P.apartmentMap '' Ca') := by
    rw [chamberZeroStabilizerIn, ← P.zeroStabilizerIn_smul, ← coe_normalizerInZeroPoint,
      P.normalizer_smul_image_apartmentMap, hsm]
  have hrel : (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).relIndex
      (P.chamberZeroStabilizerIn Ca) =
      (P.zeroStabilizer (P.apartmentMap '' Ca')).relIndex
        (P.zeroStabilizer (P.apartmentMap '' Ca)) := by
    rw [hconj, ← Subgroup.relIndex_map_map_of_injective _ _ P.zeroSubgroup.subtype_injective,
      map_zeroStabilizerIn, chamberZeroStabilizerIn, map_zeroStabilizerIn]
  obtain ⟨ν, hgen, hν⟩ := exists_isGenericCocharacter_pos ha
  have hidx := relIndex_zeroStabilizer_left_neighbor T hroots ha hc hTa hx hν
    (hIw Ca hCaC ν hgen) (hIw Ca' hCa'C ν hgen) ψ hψ hψx
  have hgapeq := affineRootGroup_add_const_eq_plus (α := ⟨a, ha⟩) hψ hc hgap
  have hval : (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).relIndex
      (P.chamberZeroStabilizerIn Ca) =
      (P.apartment.affineRootGroupPlus a ψ).relIndex (P.affineRootGroup a ψ) := by
    rw [hrel, hidx]
    exact congrArg (fun H => Subgroup.relIndex H (P.affineRootGroup a ψ)) hgapeq
  have hfinite : Finite (P.chamberZeroStabilizerIn Ca ⧸
      (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
        (P.chamberZeroStabilizerIn Ca)) := by
    have hne : ((conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
        (P.chamberZeroStabilizerIn Ca)).index ≠ 0 := by
      rw [← Subgroup.relIndex, hval]
      exact hfin
    have : ((conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
        (P.chamberZeroStabilizerIn Ca)).FiniteIndex := ⟨hne⟩
    infer_instance
  rw [hcount hfinite, hval]

end Langlands.Geometry.Building.ParahoricBuildingData
