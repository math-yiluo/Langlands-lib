import Langlands.Representation.Hecke.SphericalSplitGrid
import Langlands.Representation.Hecke.SphericalPanelIndex
import Langlands.Representation.Hecke.SphericalTits
import Langlands.Geometry.Building.AffineIwahoriTitsProof
import Langlands.Geometry.Building.AffineIwahoriTitsBuildingProof
import Langlands.Geometry.Building.AffineChamberWallComparisonProof
import Langlands.Geometry.Building.ChamberIwahoriCompactOpenProof

/-! # Translation operators at a special point in a split building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.Geometry.Building.AffineRootSystem
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarishChandraSchwartz

namespace Langlands.Hecke.SphericalTranslation

private theorem index_map {H : Type*} [Group H] (φ : H ≃* H) (J : Subgroup H) (g : H) :
    doubleCosetIndex (J.map φ.toMonoidHom) (φ g) = doubleCosetIndex J g := by
  have hc : conjSubgroup (φ g) (J.map φ.toMonoidHom) =
      (conjSubgroup g J).map φ.toMonoidHom := by
    ext x
    simp only [mem_conjSubgroup, Subgroup.mem_map_equiv, map_mul, map_inv,
      MulEquiv.symm_apply_apply]
  rw [doubleCosetIndex, hc, Subgroup.relIndex_map_map_of_injective _ _ φ.injective]
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (P : ParahoricBuildingData G)
  (hA : P.apartment.SatisfiesApartmentAxioms P.centralizer) (hm : IsMaximalTorus P.i)

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

variable [IsTopologicalGroup (rationalPoints G)]

omit [IsTopologicalGroup (rationalPoints G)] in
private theorem chamber_simple {x : P.Apartment} (C : Sector P.affineRoots x)
    (s : affineWeylGroup P.affineRoots) :
    s ∈ chamberSimpleReflections P.affineRoots (facet P.affineRoots C.point) ↔ C.gal.Simple s := by
  rw [Sector.gal, simple_iff_wall, ← affineChamberWallComparison _ _ _ C.grid.sys _ C.regular]
  constructor
  · exact fun h => ⟨s, h, rfl⟩
  · rintro ⟨t, ht, he⟩
    exact (show t = s from Subtype.ext he) ▸ ht

include hA hm in
private theorem chamber_cosets {x : P.Apartment} (C : Sector P.affineRoots x)
    (φ : rationalPoints G ≃* rationalPoints G)
    (I : OpenSubgroup (rationalPoints G)) (hI : IsCompact (I : Set (rationalPoints G)))
    (hi : I.toSubgroup = (P.parahoric (facet P.affineRoots C.point)).map φ.toMonoidHom) :
    ∃ D : Cosets C.gal I, ∀ s, s.val x = x →
      D.rep s ∈ (P.fixer (P.apartmentMap x)).map φ.toMonoidHom := by
  let A := facet P.affineRoots C.point
  have hC : IsChamber P.affineRoots A := ⟨_, C.regular, rfl⟩
  obtain ⟨hN, hZ, e, T⟩ := affineIwahoriTits F G P hA A hC
  have he (s) : s ∈ P.chamberSimpleInAffinePart e A ↔ C.gal.Simple (e s) :=
    chamber_simple P C (e s)
  have hidx (n : P.normalizerInZero) (hn : C.gal.Simple (e (P.affineTitsProjection n))) :
      doubleCosetIndex I.toSubgroup (φ n.val.val) = residueIndex F := by
    obtain ⟨ψ, hψ, a, ha, hj, v, hv, href⟩ := P.exists_simple_data (e := e)
      ((chamber_simple P C _).mpr hn)
    have hact := (P.normalizerAffineEquiv_eq_of_comparison T.action_compatible n).trans href
    rw [hi, index_map]
    exact (panel_index P hA hC hψ ha hv (P.normalizerPoint n) hact).trans
      (jump_index P.toValuationBuildingData hm a ha hj)
  have hq : 1 ≤ residueIndex F := by
    obtain ⟨i⟩ := C.simple_ne
    obtain ⟨n, hn⟩ := T.tits.surjective (e.symm (C.s i))
    have hs : C.gal.Simple (e (P.affineTitsProjection n)) := by
      rw [hn, e.apply_symm_apply]
      exact C.simple i
    rw [← hidx n hs]
    exact Nat.pos_of_ne_zero (doubleCosetIndex_ne_zero_of_compact_open I hI _)
  let f := φ.toMonoidHom.comp P.zeroSubgroup.subtype
  have hi' : (P.parahoricInZero A).map f = I.toSubgroup := by
    rw [hi, ← P.parahoricInZero_map A T.parahoric_le_zero, Subgroup.map_map]
  obtain ⟨D, hD⟩ := exists_cosets T.tits C.gal e he I f
    (φ.injective.comp Subtype.val_injective) hi' (residueIndex F) hq hidx
  refine ⟨D, fun s hs => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hD s
  refine ⟨n.val.val, P.mem_fixer.mpr ?_, hn'.symm⟩
  change (P.normalizerPoint n : rationalPoints G) • P.apartmentMap x = _
  rw [P.normalizer_smul_apartmentMap, ← P.apartment.normalizerAffineEquiv_apply,
    P.normalizerAffineEquiv_eq_of_comparison T.action_compatible n, hn, hs]

variable [T2Space (rationalPoints G)] [MeasurableSpace (rationalPoints G)]
  [BorelSpace (rationalPoints G)]

include hA hm in
/-- Translation operators for a compact open containing a conjugate of the special point fixer. -/
theorem building_data (hne : (relativeRoots P.i).Nonempty)
    {x : P.Apartment} (hx : IsSpecialPoint P.affineRoots x)
    (g : rationalPoints G)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hfix : (P.fixer (P.apartmentMap x)).map (MulAut.conj g).toMonoidHom ≤ K.toSubgroup)
    (ν : Measure (rationalPoints G)) [ν.IsHaarMeasure] [IsMulRightInvariant ν] [IsInvInvariant ν] :
    Nonempty (TranslationData.{u,u} ν K hK) := by
  obtain ⟨C⟩ := Sector.nonempty (split_grid P.toValuationBuildingData hm
    hA.isAffineRootSystem_affineRoots hx hne)
  let A := facet P.affineRoots C.point
  have hC : IsChamber P.affineRoots A := ⟨_, C.regular, rfl⟩
  let φ := MulAut.conj g
  let c := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  let I : OpenSubgroup (rationalPoints G) := ⟨(P.parahoric A).map φ.toMonoidHom,
    c.isOpenMap _ (P.isOpen_chamberIwahori_actual hA hC)⟩
  have hI : IsCompact (I : Set (rationalPoints G)) :=
    (P.isCompact_chamberIwahori_actual hA hC).image c.continuous
  have hIK : I ≤ K := (Subgroup.map_mono
    (ParahoricBuildingData.parahoric_le_fixer_of_mem_facetClosure
      (P := P) hA C.incident)).trans hfix
  obtain ⟨D, hD⟩ := chamber_cosets P hA hm C φ I hI rfl
  refine ⟨C.data (hK := hK) (hI := hI) hIK (D.N hI ν) D.c D.c_nonneg
    (D.rules hI ν) ?_ ?_⟩
  · intro g h
    rw [D.orth hI ν g h]
    by_cases he : g = h
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]
  exact fun s hs h => D.fixing hI ν hK hIK hs (hfix (hD s h))

end Langlands.Hecke.SphericalTranslation
