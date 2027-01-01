import Langlands.Endoscopy.Weighted.FacetReflectionAtApartment
import Langlands.Endoscopy.Weighted.FacetKPApartmentPlacement
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetKPLatticePoint
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof

/-! # From comparison of Lie lattices to root reflections -/

noncomputable section
universe i x y r u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.Geometry.Building Langlands.CharZeroLocalField
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Facet
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

/-- The reduction of generation by root fixers to a comparison at all rational depths. -/
def RootReflectionReductionStatement : Prop :=
  FacetKPLatticeStatement.{i,x,y,r,u} → RootReflectionStatement.{i,x,y,r,u}

/-- Comparing the rational chart lattices with those of a Bruhat–Tits point suffices
for the generation of each relative reflection by root fixers. -/
theorem rootReflection_of_facetKPLattice : RootReflectionReductionStatement.{i,x,y,r,u} := by
  intro hA D I R k _ _ F _ _ _ _ A B P W t v N hgood hrank hv C ht hw hbase T _ a ha hs
  let : Mono a.hom.hom.left := ha.isSplitSubtorus.mono
  let : IsAffineHom C.G.X.hom := C.redG.isAffineHom
  by_cases hα : Nonempty (relativeRoots a)
  case neg =>
    obtain ⟨Dr, -⟩ := relativeRootReflectionExistence F C.G C.redG T a ha
    exact ⟨Dr, fun α => (hα ⟨α⟩).elim⟩
  obtain ⟨α⟩ := hα
  obtain ⟨-, c, hc, -⟩ := (C.mem_relativeRoots_iff ha hs α.val).mp α.property
  have hchar : ringChar 𝓀[F] = ringChar k := by
    have : CharP 𝓀[F] (ringChar k) :=
      charP_of_injective_ringHom A.residue.symm.toRingHom.injective (ringChar k)
    exact ringChar.eq 𝓀[F] (ringChar k)
  have hn : ¬ ringChar 𝓀[F] ∣ 2 := by
    rw [hchar]
    exact not_dvd_two_of_good hgood hrank (⟨c, hc⟩ : R)
  have hp : Odd (residueChar F) :=
    (residueChar_prime F).odd_of_ne_two (fun h => hn (dvd_of_eq h))
  have h2 : IsUnit (2 : 𝒪[F]) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    simpa using (mt (ringChar.spec 𝓀[F] 2).mp hn)
  obtain ⟨𝔅, hV, hUR⟩ := bruhatTitsCompletionCertificate.{u}
  let Bd := 𝔅.datum F C.G C.redG
  have hM : Bd.base.SatisfiesApartmentAxioms :=
    (hV F C.G C.redG).affineRootSystem.apartmentAxioms
  obtain ⟨p⟩ := facetKPPoint_of_pieces hA kpAdjointCompatible kpLatticePoint
    FixesRational.fixesRational
    𝔅 hV hUR hgood hrank hw ht hv hM
  have hL := kpAdjointCompatible 𝔅 hV hUR F C.G C.redG hM
  have hsep := kpLatticePoint 𝔅 hV hUR F C.G C.redG hM hL
  have hker := Bd.base.smul_eq_of_adjoint_eq_one (kpLieFiltration Bd hM) hL hsep
  have hk := (fullFixerTopology hgood hrank hw ht hv).2
  obtain ⟨h, e', he'⟩ := (maximalSplitTorusConjugacy F C.G C.redG).1
    Bd.base.S T Bd.base.i a Bd.base.isMaximalSplitTorus ha
  let e : Bd.base.S ≅ T :=
    { hom := Additive.ofMul e'.hom
      inv := Additive.ofMul e'.inv
      hom_inv_id := congrArg Additive.ofMul e'.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e'.inv_hom_id }
  have he : Bd.base.i ≫ (C.G.innerIso h).hom = CommGroupScheme.groupHom e.hom ≫ a := he'
  obtain ⟨x, hx⟩ := p.apartment_placement hL hsep h2 ha hs h e he
  exact C.rootReflections_of_apartment Bd.base hM hp hker hbase.some.special hk ha hs x h
    (fun g => by rw [← hx]; exact p.fixer g) e he

end Langlands.Endoscopy.Weighted.Facet
