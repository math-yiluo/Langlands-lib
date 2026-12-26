import Langlands.Geometry.Building.KPCharacterMoyPrasadParabolic

/-! # Strict normal bases and transport of parabolic products through descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits.SpecialCompact Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

section Groups

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- A compact-open normal basis relative to `K0` stays one relative to any smaller
subgroup containing every member. -/
theorem compactOpenNormalBasis_of_le {K0 K1 : Subgroup H} {B : Set (Subgroup H)}
    (hB : CompactOpenNormalBasis K0 B) (h10 : K1 ≤ K0) (hB1 : ∀ K ∈ B, K ≤ K1) :
    CompactOpenNormalBasis K1 B := by
  refine ⟨fun K hK => ?_, hB.2⟩
  obtain ⟨hle, hn, ho, hc⟩ := hB.1 K hK
  refine ⟨hB1 K hK, ?_, ho, hc⟩
  rw [Subgroup.normal_subgroupOf_iff (hB1 K hK)]
  rw [Subgroup.normal_subgroupOf_iff hle] at hn
  exact fun h k hh hk => hn h k hh (h10 hk)

end Groups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Each deeper weak group is contained and normal in the strict group as well.
This uses the very same basis, at every point of the reduced building. -/
theorem characterMoyPrasadPlus_normalBasis_of_parabolic
    (h : CharacterMoyPrasadParabolicStatement.{u})
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (y : P.ReducedBuilding) (r : ℝ≥0) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    CompactOpenNormalBasis (P.characterMoyPrasadPlus hP y r)
      (Set.range fun s : Set.Ioi r => P.characterMoyPrasad hP y s) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  refine compactOpenNormalBasis_of_le ((h F G P hP).2 x g r).2 ?_ ?_
  · exact iSup₂_le fun s hs => P.characterMoyPrasad_antitone hP _ (le_of_lt hs)
  · rintro _ ⟨s, rfl⟩ a ha
    exact (P.mem_characterMoyPrasadPlus hP _ r a).mpr ⟨s.val, s.property, ha⟩

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- For any special torus and lift, the same factorization and the same
three normal-basis assertions apply to translates of the inverse images.
The strict inverse image is taken after forming the supremum upstairs. -/
theorem characterMoyPrasadParabolic_comap_of_descent
    (h : CharacterMoyPrasadParabolicStatement.{u}) (hd : CharacterMoyPrasadDescentStatement.{u})
    (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) :
    let ιK := rationalExtend F (UnramifiedClosure F) G
    let U := fun x => L.buildingData.moyPrasad L.centralizer_isTorus (L.e x)
    let K := fun (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0) =>
      ((U x r).comap ιK).map (MulAut.conj g).toMonoidHom
    let Kplus := fun (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0) =>
      ((⨆ (s : ℝ≥0) (_ : r < s), U x s).comap ιK).map (MulAut.conj g).toMonoidHom
    HasMoyPrasadParabolicDecomposition (P.characterCentralizerFiltration hP) K Kplus ∧
    ∀ (x : P.Apartment) (g : rationalPoints G) (r : ℝ≥0),
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      let B := Set.range fun s : Set.Ioi r => K x g s
      CompactOpenNormalBasis (K x g 0) B ∧ CompactOpenNormalBasis (K x g r) B ∧
        CompactOpenNormalBasis (Kplus x g r) B := by
  intro ιK U K Kplus
  have hw : K = fun x g r => P.characterMoyPrasad hP (g • P.apartmentMap x) r := by
    funext x g r
    rw [P.characterMoyPrasad_smul, P.characterMoyPrasad_apartmentMap]
    exact congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) (hd F G P hP t L x r).1
  have hs : Kplus = fun x g r => P.characterMoyPrasadPlus hP (g • P.apartmentMap x) r := by
    funext x g r
    rw [P.characterMoyPrasadPlus_smul, P.characterMoyPrasadPlus_apartmentMap]
    exact congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) (hd F G P hP t L x r).2.1
  rw [hw, hs]
  refine ⟨(h F G P hP).1, ?_⟩
  intro x g r
  obtain ⟨h₀, hr⟩ := (h F G P hP).2 x g r
  exact ⟨h₀, hr, characterMoyPrasadPlus_normalBasis_of_parabolic h P hP (g • P.apartmentMap x) r⟩

end Langlands.Geometry.Building
