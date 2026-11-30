import Langlands.Geometry.Building.TitsChamberCount
import Langlands.Geometry.Building.RankOneChart
import Langlands.Group.TitsAdmissibleSubparabolic

/-! # Vertex stabilizers of a rank-one building are rank-one parabolic subgroups

Let `Ca` be a chamber of the apartment, given in a rank-one chart as the points with coordinate
in `(n, n + 1)`, and let `x` be one of its two vertices. Under KP Axiom 4.1.9 for `Ca`, the
stabilizer in `G(F)^0` of the facet of `x` is a standard parabolic subgroup `B ∪ BsB` for a
single simple reflection `s` (`IsBuildingTitsSystem.exists_facetZeroStabilizer_eq_singleton`):
every facet between `x` and `Ca` in the face order is `x` or `Ca`. Consequently there is a
representative `n` of `s` such that, whenever the index `[I : I ∩ nIn⁻¹]` is finite, the number
of chambers through `x` is `[I : I ∩ nIn⁻¹] + 1`
(`IsBuildingTitsSystem.ncard_chambers_apartment_vertex`).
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
  {P : ParahoricBuildingData G} {Ca : Set P.Apartment} {W : Type u} [Group W]
  {π : P.normalizerInZero →* W} {Sgen : Set W}

namespace IsBuildingTitsSystem

variable (hD : P.toValuationBuildingData.SatisfiesApartmentAxioms)
  (hT : P.IsBuildingTitsSystem Ca π Sgen)
include hD hT

/-- **Vertex stabilizers in rank one.** If `Ca` is the chamber `(n, n + 1)` of a rank-one chart
and `x` is one of its vertices, the stabilizer of the facet of `x` is the standard parabolic
subgroup of a single simple reflection. -/
theorem exists_facetZeroStabilizer_eq_singleton
    (T : AffineRootSystem.RankOneChart P.affineRoots) {n : ℤ}
    (hCa : Ca = T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)) {x : P.Apartment}
    (hx : T.coord x = n ∨ T.coord x = n + 1) :
    ∃ (s : W) (hs : s ∈ Sgen),
      P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) =
        hT.isTitsSystem.standardParabolicSubgroup (Set.singleton_subset_iff.2 hs) := by
  classical
  have hCaC : AffineRootSystem.IsChamber P.affineRoots Ca := (T.isChamber_iff Ca).2 ⟨n, hCa⟩
  let CaF : BuildingFacet P.toValuationBuildingData := ⟨P.apartmentMap '' Ca, P.toValuationBuildingData.isFacet_image hCaC.isFacet⟩
  have hStabCa : P.facetZeroStabilizer CaF = P.chamberZeroStabilizerIn Ca := rfl
  set Fx := P.buildingFacetAt (P.apartmentMap x) with hFxdef
  -- A point `c` of `Ca`, whose facet is `Ca`.
  obtain ⟨c, hc⟩ := T.coord_surjective (n + 1 / 2)
  have hfl : ⌊T.coord c⌋ = n := by
    rw [Int.floor_eq_iff, hc]
    constructor <;> linarith
  have hcnot : ∀ k : ℤ, T.coord c ≠ k := by
    intro k hk
    rw [hc] at hk
    have h1 : n < k := by
      have : (n : ℝ) < k := by linarith
      exact_mod_cast this
    have h2 : k < n + 1 := by
      have : (k : ℝ) < n + 1 := by linarith
      exact_mod_cast this
    omega
  have hCa_facet : Ca = AffineRootSystem.facet P.affineRoots c := by
    ext y
    rw [T.mem_facet_iff hcnot, hfl, hCa]
    rfl
  have hCaF_val : CaF.val =
      P.toValuationBuildingData.translatedApartmentMap 1 '' AffineRootSystem.facet P.affineRoots c := by
    change P.apartmentMap '' Ca = _
    rw [hCa_facet]
    simp only [ValuationBuildingData.translatedApartmentMap_one]
  have hclosure : P.toValuationBuildingData.buildingFacetClosure CaF =
      P.toValuationBuildingData.translatedApartmentMap 1 '' AffineRootSystem.facetClosure P.affineRoots c :=
    P.toValuationBuildingData.buildingFacetClosure_eq_image hD CaF 1 c hCaF_val
  have hmemcl : ∀ z, z ∈ AffineRootSystem.facetClosure P.affineRoots c ↔
      (n : ℝ) ≤ T.coord z ∧ T.coord z ≤ n + 1 := fun z => by
    rw [T.mem_facetClosure_iff hcnot, hfl]
  -- The facet of `x` lies in the closure of `Ca`.
  have hFxCa : FacetPrecedes P.toValuationBuildingData Fx CaF := by
    apply (P.toValuationBuildingData.mem_buildingFacetClosure_iff_facetPrecedes hD CaF _).1
    rw [hclosure]
    refine ⟨x, (hmemcl x).2 ?_, by simp⟩
    rcases hx with h | h <;> rw [h] <;> constructor <;> linarith
  have hI : P.chamberZeroStabilizerIn Ca ≤ P.facetZeroStabilizer Fx :=
    (hT.facetPrecedes_iff Fx CaF).1 hFxCa
  -- The facet of `x` is not `Ca`.
  have hFxne : Fx ≠ CaF := by
    intro h
    have hxm : P.apartmentMap x ∈ Fx.val := P.toValuationBuildingData.mem_buildingFacetAt _
    rw [h] at hxm
    obtain ⟨y, hy, hyx⟩ := hxm
    have hyx' : y = x := P.toValuationBuildingData.apartmentMap_injective' hyx
    rw [hyx', hCa] at hy
    rcases hx with h' | h' <;> rw [Set.mem_preimage, h'] at hy <;> simp at hy
  -- Write the stabilizer of `x` as a standard parabolic subgroup `G_X`.
  obtain ⟨X, hXS, hX⟩ := hT.isTitsSystem.exists_eq_standardParabolic _ hI
  have hXne : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    apply hFxne
    apply hT.bijOn_facetZeroStabilizer.injOn (Set.mem_univ _) (Set.mem_univ _)
    rw [hStabCa]
    apply SetLike.coe_injective
    rw [hX, hT.isTitsSystem.standardParabolic_empty]
  obtain ⟨s, hsX⟩ := hXne
  have hs : s ∈ Sgen := hXS hsX
  set Gs := hT.isTitsSystem.standardParabolicSubgroup (Set.singleton_subset_iff.2 hs) with hGs
  have hGsle : Gs ≤ P.facetZeroStabilizer Fx := by
    intro g hg
    rw [← SetLike.mem_coe, hX]
    obtain ⟨w, hw, hgw⟩ := hg
    exact ⟨w, Subgroup.closure_mono (Set.singleton_subset_iff.2 hsX) hw, hgw⟩
  have hIGs : P.chamberZeroStabilizerIn Ca ≤ Gs := hT.isTitsSystem.le_of_coe_eq rfl
  have hGsadm : IsAdmissibleParabolic (P.chamberZeroStabilizerIn Ca) π Sgen Gs :=
    hT.isTitsSystem.isAdmissibleParabolic_of_le
      ⟨1, show conjugateSubgroup 1 _ ≤ _ from (conjugateSubgroup_one _).le.trans hIGs⟩
      (hT.bijOn_facetZeroStabilizer.mapsTo (Set.mem_univ Fx)) hGsle
  obtain ⟨F', hF'⟩ := hT.exists_facetZeroStabilizer_eq hGsadm
  have hF'Ca : FacetPrecedes P.toValuationBuildingData F' CaF := by
    apply (hT.facetPrecedes_iff F' CaF).2
    rw [hF', hStabCa]
    exact hIGs
  have hFxF' : FacetPrecedes P.toValuationBuildingData Fx F' := by
    apply (hT.facetPrecedes_iff Fx F').2
    rw [hF']
    exact hGsle
  -- Every facet between `x` and `Ca` is `x` or `Ca`.
  have hcases : F' = Fx ∨ F' = CaF := by
    obtain ⟨p, hp⟩ := F'.property.nonempty
    have hpcl : p ∈ P.toValuationBuildingData.buildingFacetClosure CaF :=
      (P.toValuationBuildingData.facetPrecedes_iff_subset_buildingFacetClosure hD F' CaF).1 hF'Ca hp
    rw [hclosure] at hpcl
    obtain ⟨z, hz, rfl⟩ := hpcl
    have hF'eq : P.toValuationBuildingData.buildingFacetAt (P.toValuationBuildingData.translatedApartmentMap 1 z) = F' :=
      (P.toValuationBuildingData.buildingFacetAt_eq_iff_mem hD _ F').2 hp
    by_cases hzint : ∃ k : ℤ, T.coord z = k
    · left
      obtain ⟨k, hk⟩ := hzint
      have hxcl : P.apartmentMap x ∈ P.toValuationBuildingData.buildingFacetClosure F' :=
        (P.toValuationBuildingData.mem_buildingFacetClosure_iff_facetPrecedes hD F' _).2 hFxF'
      rw [← hF'eq, P.toValuationBuildingData.buildingFacetClosure_at_translatedApartmentMap hD 1 z,
        T.facetClosure_eq_singleton hk, Set.image_singleton, Set.mem_singleton_iff] at hxcl
      rw [← hF'eq, ← hxcl]
    · right
      push Not at hzint
      have hzCa : z ∈ Ca := by
        obtain ⟨h1, h2⟩ := (hmemcl z).1 hz
        rw [hCa, Set.mem_preimage, Set.mem_Ioo]
        exact ⟨lt_of_le_of_ne h1 (fun e => hzint n e.symm),
          lt_of_le_of_ne h2 (fun e => hzint (n + 1) (by rw [e]; push_cast; ring))⟩
      rw [← hF'eq]
      apply (P.toValuationBuildingData.buildingFacetAt_eq_iff_mem hD _ CaF).2
      exact ⟨z, hzCa, by simp⟩
  rcases hcases with h | h
  · refine ⟨s, hs, ?_⟩
    rw [← h, hF']
  · exfalso
    obtain ⟨m, hm⟩ := hT.isTitsSystem.surjective s
    have hmGs : (m : P.zeroSubgroup) ∈ Gs :=
      (hT.isTitsSystem.mem_standardParabolic_singleton_iff hs _).2
        (Or.inr (hm ▸ coe_mem_cell m))
    have hmI : (m : P.zeroSubgroup) ∉ P.chamberZeroStabilizerIn Ca := by
      rw [hT.isTitsSystem.mem_iff m, hm]
      exact hT.isTitsSystem.ne_one s hs
    apply hmI
    rw [← hStabCa, ← h, hF']
    exact hmGs

/-- **Chambers through a vertex of an apartment chamber, rank one.** With `Ca`, `x` as in
`exists_facetZeroStabilizer_eq_singleton`, there is `m ∈ N(F) ∩ G(F)^0` such that, if
`[I : I ∩ mIm⁻¹]` is finite, the number of chambers whose closure contains `x` is
`[I : I ∩ mIm⁻¹] + 1`, and `m` lies in the stabilizer of `x` but not in `I`. -/
theorem ncard_chambers_apartment_vertex
    (T : AffineRootSystem.RankOneChart P.affineRoots) {n : ℤ}
    (hCa : Ca = T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)) {x : P.Apartment}
    (hx : T.coord x = n ∨ T.coord x = n + 1) :
    ∃ m : P.normalizerInZero,
      (m : P.zeroSubgroup) ∈ P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) ∧
      (m : P.zeroSubgroup) ∉ P.chamberZeroStabilizerIn Ca ∧
      (Finite (P.chamberZeroStabilizerIn Ca ⧸
          (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
            (P.chamberZeroStabilizerIn Ca)) →
        {C : BuildingFacet P.toValuationBuildingData |
            P.IsChamber C.val ∧ P.apartmentMap x ∈ P.buildingFacetClosure C}.ncard =
          (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).relIndex
            (P.chamberZeroStabilizerIn Ca) + 1) := by
  obtain ⟨s, hs, hstab⟩ := hT.exists_facetZeroStabilizer_eq_singleton hD T hCa hx
  obtain ⟨m, hm⟩ := hT.isTitsSystem.surjective s
  have hmGs : (m : P.zeroSubgroup) ∈
      hT.isTitsSystem.standardParabolicSubgroup (Set.singleton_subset_iff.2 hs) :=
    (hT.isTitsSystem.mem_standardParabolic_singleton_iff hs _).2 (Or.inr (hm ▸ coe_mem_cell m))
  refine ⟨m, hstab ▸ hmGs, ?_, fun hfin => ?_⟩
  · rw [hT.isTitsSystem.mem_iff m, hm]
    exact hT.isTitsSystem.ne_one s hs
  · have hI : P.chamberZeroStabilizerIn Ca ≤
        P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) := by
      rw [hstab]
      exact hT.isTitsSystem.le_of_coe_eq rfl
    rw [hT.ncard_chambers_mem_closure_eq_relIndex hD _ hI, hstab]
    exact hT.isTitsSystem.relIndex_standardParabolic_singleton hs m hm

end IsBuildingTitsSystem

end Langlands.Geometry.Building.ParahoricBuildingData
