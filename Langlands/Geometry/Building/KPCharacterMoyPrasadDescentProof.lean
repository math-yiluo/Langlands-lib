import Langlands.Geometry.Building.KPCharacterMoyPrasad
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescent
import Langlands.Geometry.Building.KPMoyPrasadProductLift
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof

/-! # Special-apartment independence and descent of the geometric-character groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace MaximalUnramified.BuildingData

variable {H H' : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom]
  (B : BuildingData F H) (B' : BuildingData F H')

/-- Transport the character groups along an isomorphism carrying one split torus to the other. -/
theorem map_characterMoyPrasad_comparison (e : B.S ≅ B'.S) (f : H ≅ H')
    (h : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (x : B.Apartment) (r : ℝ≥0) :
    (B.moyPrasad hT x r).map (rationalPoints.map f.hom) =
      B'.moyPrasad hT' (B.apartmentComparison B' e f h x) r := by
  rw [moyPrasad_eq_sup, moyPrasad_eq_sup, Subgroup.map_sup,
    B.map_sharpFiltration_comparison B' e f h x r,
    B'.centralizerTorusImage_eq_map_iso hT' (B.centralizerTorus hT) hT
      (B.centralizerComparisonIso B' e f h) r,
    centralizerTorusImage, centralizerTorusFiltration_eq, Subgroup.map_map, Subgroup.map_map]
  congr 2
  refine MonoidHom.ext fun z => ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  change rationalPoints.map f.hom (rationalPoints.map B.centralizer.j z) =
    rationalPoints.map B'.centralizer.j (rationalPoints.map (B.centralizerComparisonIso B' e f h).hom z)
  rw [← rationalPoints.map_comp_apply, ← rationalPoints.map_comp_apply,
    centralizerComparisonIso_hom_comp]

/-- Changing the apartment presenting the same point leaves the upstairs group unchanged. -/
theorem characterMoyPrasad_eq_of_isSameBuildingPoint (C : BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    (x : B.Apartment) (y : C.Apartment) (hsame : B.IsSameBuildingPoint C x y) (r : ℝ≥0) :
    B.moyPrasad hT x r = C.moyPrasad hU y r := by
  obtain ⟨g, e, he, hx⟩ := hsame
  have hm := B.map_characterMoyPrasad_comparison C e (H.innerIso g) he hT hU x r
  rw [rationalPoints_map_innerIso] at hm
  have hy : C.apartmentMap y = g⁻¹ • C.apartmentMap (B.apartmentComparison C e (H.innerIso g) he x) := by
    rw [← B.buildingComparison_apartmentMap C e (H.innerIso g) he x, hx, inv_smul_smul]
  have heq := (localMoyPrasadGroupProperties F H C hU).2.1.1 g⁻¹ _ y hy r
  rw [← heq, ← hm, Subgroup.map_map]
  conv_lhs => rw [← Subgroup.map_id (B.moyPrasad hT x r)]
  congr 1
  refine MonoidHom.ext fun k => ?_
  simp [mul_assoc]

end MaximalUnramified.BuildingData

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

open private unramifiedComparisonFieldsAffineHom from
  Langlands.Geometry.Building.KPUnramifiedComparisonFieldStatements
attribute [local instance] unramifiedComparisonFieldsAffineHom

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

local notation "ιK" => rationalExtend F (UnramifiedClosure F) G

/-- All special lifts give the same upstairs subgroup, before taking rational points. -/
theorem characterMoyPrasad_eq_chosen (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) :
    L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r =
      P.unramifiedApartmentLift.2.buildingData.moyPrasad
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r := by
  symm
  apply MaximalUnramified.BuildingData.characterMoyPrasad_eq_of_isSameBuildingPoint
  simpa only [MaximalUnramified.BuildingData.IsSameBuildingPoint,
    MaximalUnramified.BuildingData.AutomorphismMapsPoint, Iso.refl_trans] using
    P.identityMapsMoyPrasadLift hP x moyPrasadUnramifiedLiftTransport L

theorem comap_characterCentralizer_eq (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) :
    ((L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r).comap ιK).comap
      (rationalPoints.map P.centralizer.j) = (P.characterCentralizerFiltration hP).filtration r := by
  rw [L.characterMoyPrasad_eq_chosen hP, P.characterCentralizerFiltration_eq_comap hP x r]

/-- A small displacement into a chamber retains all positive-depth generators at depth zero. -/
private theorem exists_chamber_comap_character_le (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) :
    ∃ (C : Set P.Apartment) (x' : P.Apartment),
      AffineRootSystem.IsChamber P.affineRoots C ∧ x' ∈ C ∧
      (L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r).comap ιK ≤ P.parahoricAt x' := by
  obtain ⟨v, hreg, hbound⟩ := L.exists_regular_vadd x r hr
  let x' := (Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ x
  refine ⟨AffineRootSystem.facet P.affineRoots x', x', ⟨_, hreg, rfl⟩,
    AffineRootSystem.mem_facet_self _ _, ?_⟩
  rw [← L.comap_moyPrasad_zero hP]
  apply Subgroup.comap_mono
  rw [MaximalUnramified.BuildingData.moyPrasad_le_iff]
  refine ⟨(L.buildingData.centralizerTorusImage_antitone L.centralizer_isTorus
    (zero_le : (0 : ℝ≥0) ≤ r)).trans (L.buildingData.centralizerTorusImage_le_moyPrasad _ _ _), ?_⟩
  intro b
  refine le_trans ?_ (L.buildingData.filtration_le_moyPrasad _ _ b 0)
  apply L.filtration_le_filtration_vadd x v b.1 r 0
  have := hbound b.1 b.2
  push_cast
  linarith

/-- For a sign product ordered by increasing ratios, cuts in the ratio order are
opposite signs for a suitable real cocharacter. Separate each factor upstairs and
apply root descent, retaining the full block in the multipliable case. -/
private theorem orderedProduct_mem_character (hP : P.SatisfiesApartmentAxioms)
    (y : P.Apartment) (r : ℝ≥0) (hr : 0 < r)
    (lam w₀ : V P.S) (n : ℕ) (a : Fin n → characterLattice P.S)
    (ha : ∀ j, a j ∈ relativeRoots P.i) (hw₀ : ∀ j, 0 < eval P.S (a j) w₀)
    (hmono : StrictMono fun j => eval P.S (a j) lam / eval P.S (a j) w₀)
    (u : Fin n → rationalPoints G) (hu : ∀ j, u j ∈ P.rootGroup (a j))
    (hprod : ιK (List.ofFn u).prod ∈
      L.buildingData.moyPrasad L.centralizer_isTorus (L.e y) r) :
    (List.ofFn u).prod ∈ (P.characterCentralizerFiltration hP).moyPrasad y r := by
  have hQ := L.isRationalMoyPrasadFamily_character hP
  have hIw := (MaximalUnramified.localMoyPrasadGroupProperties F _ L.buildingData
    L.centralizer_isTorus).2.2.2.2.1
  have hsep : ∀ j, ιK (u j) ∈ L.buildingData.moyPrasad L.centralizer_isTorus (L.e y) r := by
    refine mem_of_ofFn_prod_mem_of_strictMono
      (L.buildingData.moyPrasad L.centralizer_isTorus (L.e y) r)
      (fun c => L.buildingData.rootGroupSpan
        (L.buildingData.negativePairingRoots (L.descentVector (lam - c • w₀))))
      (fun c => L.buildingData.rootGroupSpan
        (L.buildingData.positivePairingRoots (L.descentVector (lam - c • w₀))))
      ?_ n (fun j => ιK (u j)) _ hmono ?_ ?_ ?_
    · intro c x z hx hz hxz
      obtain ⟨h1, -, h3⟩ := hIw (L.descentVector (lam - c • w₀)) (L.e y) r hr x hx 1
        (Subgroup.one_mem _) z hz (by rwa [mul_one])
      exact ⟨h1, h3⟩
    · intro j c hc
      have h0 := hw₀ j
      have hlt : eval P.S (a j) lam < c * eval P.S (a j) w₀ := (div_lt_iff₀ h0).mp hc
      refine L.extend_mem_negative_of_neg ⟨a j, ha j⟩ _ ?_ (u j) (hu j)
      simp only [map_sub, map_smul, smul_eq_mul]
      linarith
    · intro j c hc
      have h0 := hw₀ j
      have hlt : c * eval P.S (a j) w₀ < eval P.S (a j) lam := (lt_div_iff₀ h0).mp hc
      refine L.extend_mem_positive_of_pos ⟨a j, ha j⟩ _ ?_ (u j) (hu j)
      simp only [map_sub, map_smul, smul_eq_mul]
      linarith
    · have hl : (List.ofFn fun j => ιK (u j)) = (List.ofFn u).map ιK := by
        rw [List.map_ofFn]
        rfl
      rw [hl, ← map_list_prod]
      exact hprod
  apply Subgroup.list_prod_mem
  refine List.forall_mem_ofFn_iff.mpr fun j => ?_
  have hblock := hQ.mem_filtrationBlock y ⟨a j, ha j⟩ r _ (hu j) (hsep j)
  apply le_sup_right (a := (P.characterCentralizerFiltration hP).image r)
  exact (le_iSup (fun b : relativeRoots P.i =>
    Subgroup.closure (P.apartment.filtrationBlock y (fun _ => (r : ℝ)) b)) ⟨a j, ha j⟩)
      (Subgroup.subset_closure hblock)

/-- Positive-depth descent by factoring in a nearby chamber and testing each
ordered product at the original point. -/
private theorem comap_characterMoyPrasad_le (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) :
    (L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r).comap ιK ≤
      (P.characterCentralizerFiltration hP).moyPrasad x r := by
  classical
  intro g hg
  have hIwK := (MaximalUnramified.localMoyPrasadGroupProperties F _ L.buildingData
    L.centralizer_isTorus).2.2.2.2.1
  obtain ⟨C, x', hC, hx'C, hle⟩ := L.exists_chamber_comap_character_le hP x r hr
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  obtain ⟨lamN, nneg, aneg, haneg, hrneg, hmonoN⟩ :=
    exists_sorted_indivisiblePositiveRoots hP (-ν)
  obtain ⟨lamP, npos, apos, hapos, hrpos, hmonoP⟩ := exists_sorted_indivisiblePositiveRoots hP ν
  obtain ⟨-, hIw, -⟩ := P.chamberIwahoriDecomposition hP C x' ν hC hx'C hν
  obtain ⟨hpar, -, -, -, -, -, hord⟩ := hIw
  have hgC : g ∈ P.chamberIwahori C := hpar ▸ hle hg
  obtain ⟨-, -, -, -, -, hrange⟩ := hord false nneg npos aneg apos haneg hrneg hapos hrpos
  obtain ⟨⟨n, z, u⟩, hp⟩ := (Set.ext_iff.mp hrange g).mpr hgC
  subst hp
  -- Root memberships and signs.
  have hnegmem : ∀ j, aneg j ∈ RelativeRoot.indivisiblePositiveRoots P.i (-ν) :=
    fun j => hrneg ▸ Set.mem_range_self j
  have hposmem : ∀ j, apos j ∈ RelativeRoot.indivisiblePositiveRoots P.i ν :=
    fun j => hrpos ▸ Set.mem_range_self j
  have hnroot : ∀ j, (n j : rationalPoints G) ∈ P.rootGroup (aneg j) :=
    fun j => chamberRootBlock_false_subset_rootGroup x' (aneg j) _ (n j).2
  have huroot : ∀ j, (u j : rationalPoints G) ∈ P.rootGroup (apos j) :=
    fun j => chamberRootBlock_false_subset_rootGroup x' (apos j) _ (u j).2
  set nu0 : V P.S := (1 : ℝ) ⊗ₜ[ℤ] ν with hnu0
  have hnegsign : ∀ j, eval P.S (aneg j) nu0 < 0 := fun j => by
    have h2 := (hnegmem j).2
    rw [map_neg] at h2
    rw [hnu0, eval_tmul, one_mul]
    exact_mod_cast neg_pos.mp h2
  have hpossign : ∀ j, 0 < eval P.S (apos j) nu0 := fun j => by
    rw [hnu0, eval_tmul, one_mul]
    exact_mod_cast (hposmem j).2
  -- The three factors.
  set N := (List.ofFn fun j => (n j : rationalPoints G)).prod with hN
  set U := (List.ofFn fun j => (u j : rationalPoints G)).prod with hU
  have hgQ : ιK N * ιK (rationalPoints.map P.centralizer.j (z : rationalPoints P.centralizer.Z)) *
      ιK U ∈ L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r := by
    rw [← map_mul, ← map_mul]
    exact hg
  have hNspan : ιK N ∈ L.buildingData.rootGroupSpan
      (L.buildingData.negativePairingRoots (L.descentVector nu0)) := by
    rw [hN, map_list_prod, List.map_ofFn]
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      L.extend_mem_negative_of_neg ⟨aneg j, (hnegmem j).1.1⟩ nu0 (hnegsign j) _ (hnroot j))
  have hUspan : ιK U ∈ L.buildingData.rootGroupSpan
      (L.buildingData.positivePairingRoots (L.descentVector nu0)) := by
    rw [hU, map_list_prod, List.map_ofFn]
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      L.extend_mem_positive_of_pos ⟨apos j, (hposmem j).1.1⟩ nu0 (hpossign j) _ (huroot j))
  have hzspan := L.centralizer_mem_pairingLeviSpan_descent_tmul ν (z : rationalPoints P.centralizer.Z)
  obtain ⟨hNQ, hzQ, hUQ⟩ := hIwK (L.descentVector nu0) (L.e x) r hr _ hNspan _ hzspan _ hUspan hgQ
  -- The central factor.
  have hzmem : rationalPoints.map P.centralizer.j (z : rationalPoints P.centralizer.Z) ∈
      (P.characterCentralizerFiltration hP).moyPrasad x r := by
    have hz' : (z : rationalPoints P.centralizer.Z) ∈ (P.characterCentralizerFiltration hP).filtration r := by
      rw [← L.comap_characterCentralizer_eq hP x r]
      exact hzQ
    exact (P.characterCentralizerFiltration hP).image_le_moyPrasad x r
      (Subgroup.mem_map_of_mem _ hz')
  -- The root factors.
  have hNmem : N ∈ (P.characterCentralizerFiltration hP).moyPrasad x r := by
    exact L.orderedProduct_mem_character hP x r hr lamN ((1 : ℝ) ⊗ₜ[ℤ] (-ν)) nneg aneg
      (fun j => (hnegmem j).1.1)
      (fun j => by rw [eval_tmul, one_mul]; exact_mod_cast (hnegmem j).2) hmonoN
      (fun j => (n j : rationalPoints G)) hnroot hNQ
  have hUmem : U ∈ (P.characterCentralizerFiltration hP).moyPrasad x r := by
    exact L.orderedProduct_mem_character hP x r hr lamP ((1 : ℝ) ⊗ₜ[ℤ] ν) npos apos
      (fun j => (hposmem j).1.1)
      (fun j => by rw [eval_tmul, one_mul]; exact_mod_cast (hposmem j).2) hmonoP
      (fun j => (u j : rationalPoints G)) huroot hUQ
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hNmem hzmem) hUmem
/-- The inverse image from the special apartment equals the rational presentation. -/
theorem comap_characterMoyPrasad_eq (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r).comap ιK =
      (P.characterCentralizerFiltration hP).moyPrasad x r := by
  apply le_antisymm
  · rcases eq_zero_or_pos r with rfl | hr
    · rw [L.comap_moyPrasad_zero hP, CentralizerFiltration.moyPrasad_zero]
    · exact L.comap_characterMoyPrasad_le hP x r hr
  · apply sup_le
    · rw [CentralizerFiltration.image, Subgroup.map_le_iff_le_comap]
      exact (L.comap_characterCentralizer_eq hP x r).ge
    · rw [KPApartmentData.sharpFiltration_eq_iSup]
      exact iSup_le fun a => (L.isRationalMoyPrasadFamily_character hP).filtration_le x a r

/-- Inverse image commutes with this directed union. -/
theorem comap_characterMoyPrasadPlus_eq (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) :
    (⨆ (s : ℝ≥0) (_ : r < s), L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) s).comap ιK =
      (P.characterCentralizerFiltration hP).moyPrasadPlus x r := by
  ext g
  rw [Subgroup.mem_comap, mem_iSup_depth_gt
    (L.buildingData.moyPrasad_antitone L.centralizer_isTorus (L.e x)),
    CentralizerFiltration.moyPrasadPlus, mem_iSup_depth_gt
      ((P.characterCentralizerFiltration hP).moyPrasad_antitone x)]
  simp only [← L.comap_characterMoyPrasad_eq hP, Subgroup.mem_comap]

/-- The image over the unramified field is the intersection with the fixed points. -/
theorem map_characterMoyPrasad_eq (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (r : ℝ≥0) :
    ((P.characterCentralizerFiltration hP).moyPrasad x r).map ιK =
      L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r ⊓
        (GaloisPoint.fixedSubgroup F (UnramifiedClosure F) G).comap
          (baseChangeCoeffEquiv F (UnramifiedClosure F) G).toMonoidHom := by
  rw [← L.comap_characterMoyPrasad_eq hP x r]
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨hg, (mem_fixed_iff (ιK g)).mpr ⟨g, rfl⟩⟩
  · rintro g ⟨hg, hfix⟩
    obtain ⟨g₀, rfl⟩ := (mem_fixed_iff g).mp hfix
    exact ⟨g₀, hg, rfl⟩

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

/-- Moy–Prasad §3.2 with base-field depths, expressed by the KP root-block presentation. -/
theorem characterMoyPrasadDescent : CharacterMoyPrasadDescentStatement.{u} := by
  intro F _ _ _ _ G _ P hP t L x r
  exact ⟨L.comap_characterMoyPrasad_eq hP x r, L.comap_characterMoyPrasadPlus_eq hP x r,
    L.comap_characterCentralizer_eq hP x r⟩

end Langlands.Geometry.Building
