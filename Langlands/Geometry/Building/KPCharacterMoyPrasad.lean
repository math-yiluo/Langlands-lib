import Langlands.Geometry.Building.KPUnramifiedRationalMoyPrasadProof
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.KPMoyPrasadDoubleRootCovarianceProof

/-! # The geometric-character Moy–Prasad filtration on the reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace ParahoricBuildingData

variable {P : ParahoricBuildingData G}

/-- All ten rational family properties hold for every compatible special apartment. -/
theorem UnramifiedComparisonTorus.ApartmentLift.isRationalMoyPrasadFamily_character
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (hP : P.SatisfiesApartmentAxioms) :
    P.IsRationalMoyPrasadFamily (fun x r =>
      (L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r).comap
        (rationalExtend F (UnramifiedClosure F) G)) := by
  have hc : P.IsUnramifiedComparison L.buildingData L.centralizer_isTorus L.e :=
    { apartmentMap_smul := L.normalizer
      rootComparison := unramifiedComparisonRootField F G P hP t L
      levi := unramifiedComparisonLeviField F G P hP t L
      comap_zero := unramifiedComparisonZeroField F G P hP t L
      isOpen := unramifiedComparisonOpenField F G P hP t L }
  exact isRationalMoyPrasadFamily_of_unramifiedComparison
    MaximalUnramified.localMoyPrasadGroupProperties hc

variable (P) (hP : P.SatisfiesApartmentAxioms)

/-- The filtration of `Z_G(S)(F)` obtained by pulling back from the character-defined
subgroups in a special apartment over `F^ur`. -/
def characterCentralizerFiltration : P.CentralizerFiltration :=
  (P.unramifiedApartmentLift.2.isRationalMoyPrasadFamily_character hP).centralizerFiltration
    (Classical.arbitrary P.Apartment)

theorem characterCentralizerFiltration_eq_comap (x : P.Apartment) (r : ℝ≥0) :
    (P.characterCentralizerFiltration hP).filtration r =
      ((P.unramifiedApartmentLift.2.buildingData.moyPrasad
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r).comap
        (rationalExtend F (UnramifiedClosure F) G)).comap (rationalPoints.map P.centralizer.j) :=
  (P.unramifiedApartmentLift.2.isRationalMoyPrasadFamily_character hP).comap_eq (Classical.arbitrary P.Apartment) x r

theorem characterCentralizerFiltration_axioms :
    (P.characterCentralizerFiltration hP).SatisfiesFiltrationAxioms :=
  (P.unramifiedApartmentLift.2.isRationalMoyPrasadFamily_character hP).satisfiesFiltrationAxioms hP _

theorem characterCentralizerFiltration_isOpen :
    (P.characterCentralizerFiltration hP).IsOpenFiltration :=
  (P.unramifiedApartmentLift.2.isRationalMoyPrasadFamily_character hP).isOpenFiltration _

theorem characterCentralizerFiltration_doubleRoot :
    (P.characterCentralizerFiltration hP).IsDoubleRootCommutatorFriendly :=
  (P.unramifiedApartmentLift.2.isRationalMoyPrasadFamily_character hP).isDoubleRootCommutatorFriendly hP _

/-- The group at a point of the reduced building, computed in a translated apartment. -/
def characterMoyPrasad (y : P.ReducedBuilding) (r : ℝ≥0) : Subgroup (rationalPoints G) :=
  ((P.characterCentralizerFiltration hP).exists_isMoyPrasadAt y r).choose

/-- Every presentation in a translated apartment gives the same group. -/
theorem characterMoyPrasad_eq_of_isMoyPrasadAt {y : P.ReducedBuilding} {r : ℝ≥0}
    {Q : Subgroup (rationalPoints G)}
    (hQ : (P.characterCentralizerFiltration hP).IsMoyPrasadAt y r Q) :
    P.characterMoyPrasad hP y r = Q :=
  moyPrasadDoubleRootCovariance F G P (P.characterCentralizerFiltration hP) hP
    (P.characterCentralizerFiltration_axioms hP) (P.characterCentralizerFiltration_doubleRoot hP)
    y r _ _ ((P.characterCentralizerFiltration hP).exists_isMoyPrasadAt y r).choose_spec hQ

theorem characterMoyPrasad_apartmentMap (x : P.Apartment) (r : ℝ≥0) :
    P.characterMoyPrasad hP (P.apartmentMap x) r = (P.characterCentralizerFiltration hP).moyPrasad x r :=
  P.characterMoyPrasad_eq_of_isMoyPrasadAt hP
    ((P.characterCentralizerFiltration hP).isMoyPrasadAt_apartmentMap x r)

theorem characterMoyPrasad_smul (g : rationalPoints G) (y : P.ReducedBuilding) (r : ℝ≥0) :
    P.characterMoyPrasad hP (g • y) r =
      (P.characterMoyPrasad hP y r).map (MulAut.conj g).toMonoidHom :=
  P.characterMoyPrasad_eq_of_isMoyPrasadAt hP
    (((P.characterCentralizerFiltration hP).exists_isMoyPrasadAt y r).choose_spec.smul g)

/-- The depth-zero group is exactly the parahoric at this point. -/
theorem characterMoyPrasad_zero (y : P.ReducedBuilding) (Q : Subgroup (rationalPoints G)) :
    P.characterMoyPrasad hP y 0 = Q ↔ P.IsParahoricAt y Q := by
  constructor
  · rintro rfl
    obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
    rw [P.characterMoyPrasad_smul, P.characterMoyPrasad_apartmentMap,
      CentralizerFiltration.moyPrasad_zero]
    exact (P.isParahoricAt_apartmentMap x).smul P g
  · rintro ⟨g, x, rfl, rfl⟩
    rw [P.characterMoyPrasad_smul, P.characterMoyPrasad_apartmentMap,
      CentralizerFiltration.moyPrasad_zero]

theorem characterMoyPrasad_antitone (y : P.ReducedBuilding) : Antitone (P.characterMoyPrasad hP y) := by
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  intro r s hrs
  rw [P.characterMoyPrasad_smul, P.characterMoyPrasad_smul,
    P.characterMoyPrasad_apartmentMap, P.characterMoyPrasad_apartmentMap]
  exact Subgroup.map_mono ((P.characterCentralizerFiltration hP).moyPrasad_antitone x hrs)

/-- Strict depth `r+` on the reduced building. -/
def characterMoyPrasadPlus (y : P.ReducedBuilding) (r : ℝ≥0) : Subgroup (rationalPoints G) :=
  ⨆ (s : ℝ≥0) (_ : r < s), P.characterMoyPrasad hP y s

theorem characterMoyPrasadPlus_apartmentMap (x : P.Apartment) (r : ℝ≥0) :
    P.characterMoyPrasadPlus hP (P.apartmentMap x) r =
      (P.characterCentralizerFiltration hP).moyPrasadPlus x r := by
  simp only [characterMoyPrasadPlus, characterMoyPrasad_apartmentMap, CentralizerFiltration.moyPrasadPlus]

theorem characterMoyPrasadPlus_smul (g : rationalPoints G) (y : P.ReducedBuilding) (r : ℝ≥0) :
    P.characterMoyPrasadPlus hP (g • y) r =
      (P.characterMoyPrasadPlus hP y r).map (MulAut.conj g).toMonoidHom := by
  simp only [characterMoyPrasadPlus, characterMoyPrasad_smul, Subgroup.map_iSup]

/-- The strict-depth supremum of a decreasing family of subgroups is its union. -/
theorem mem_iSup_depth_gt {A : Type*} [Group A] {J : ℝ≥0 → Subgroup A} (hJ : Antitone J)
    {g : A} {r : ℝ≥0} :
    g ∈ (⨆ (s : ℝ≥0) (_ : r < s), J s) ↔ ∃ s : ℝ≥0, r < s ∧ g ∈ J s := by
  have : Nonempty {s : ℝ≥0 // r < s} := ⟨⟨r + 1, lt_add_one r⟩⟩
  rw [iSup_subtype', Subgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩, fun ⟨s, hs, hg⟩ => ⟨⟨s, hs⟩, hg⟩⟩
  · intro s t
    exact ⟨⟨min s.1 t.1, lt_min s.2 t.2⟩, hJ (min_le_left _ _), hJ (min_le_right _ _)⟩

theorem mem_characterMoyPrasadPlus (y : P.ReducedBuilding) (r : ℝ≥0) (g : rationalPoints G) :
    g ∈ P.characterMoyPrasadPlus hP y r ↔ ∃ s : ℝ≥0, r < s ∧ g ∈ P.characterMoyPrasad hP y s :=
  mem_iSup_depth_gt (P.characterMoyPrasad_antitone hP y)

end ParahoricBuildingData

/-- Descent of the weak and strict groups for every special-torus lift, with the same
centralizer filtration and both root gradients at the indicated common depth. -/
def CharacterMoyPrasadDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (x : P.Apartment) (r : ℝ≥0),
      let ιK := rationalExtend F (UnramifiedClosure F) G
      let U := L.buildingData.moyPrasad L.centralizer_isTorus (L.e x)
      let Zf := P.characterCentralizerFiltration hP
      (U r).comap ιK = Zf.moyPrasad x r ∧
      (⨆ (s : ℝ≥0) (_ : r < s), U s).comap ιK = Zf.moyPrasadPlus x r ∧
      ((U r).comap ιK).comap (rationalPoints.map P.centralizer.j) = Zf.filtration r

end Langlands.Geometry.Building
