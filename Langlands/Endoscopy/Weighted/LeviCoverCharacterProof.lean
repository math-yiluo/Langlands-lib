import Langlands.Endoscopy.Weighted.LeviCoverHeightInputs
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # The rational characters of `R_sc`, `R` and `D`

Proof of `LeviCoverCharacterStatement` (Waldspurger 2009, §1.3 and §4.4, p. 147): for the
preimage `R_sc` of a Levi subgroup `R` of the connected centralizer `D` in the simply connected
cover of the derived group of `D`, every rational character of `R_sc` has a positive multiple
restricted from `R`, and every rational character of `R` trivial on `R_sc` has a positive
multiple restricted from `D`. See the Markdown page for the route. -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.CoverPreimage

/-- **The rational characters of `R_sc`, `R` and `D`** (Waldspurger 2009, §1.3 and §4.4,
p. 147). -/
theorem leviCoverCharacter : LeviCoverCharacterStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i₀ j₀ P C L Cv
  have hcov := Cv.isCover
  have hG := hcov.isConnectedReductive
  have : IsAffineHom P.D.X.hom := hG.isAffineHom
  have : Smooth P.D.X.hom := hG.smooth
  have hd := hcov.isDerivedSubgroup
  have : IsClosedImmersion Cv.d.hom.hom.left := hd.1
  have : Mono Cv.d.hom.hom := Over.mono_of_mono_left _
  have hπ : IsCentralFppfCover Cv.πD :=
    isCentralFppfCover_of_isCentralIsogeny hcov.isSimplyConnectedCover.isCentralIsogeny
  -- the inclusion `j : R ⟶ D` is a monomorphism
  have : Mono L.p.hom.hom := L.isParabolic.mono
  have : IsClosedImmersion L.l.hom.hom.left := L.isLevi.isClosedSubgroup
  have : Mono L.l.hom.hom := Over.mono_of_mono_left _
  have : Mono (L.l ≫ L.p).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  -- a central torus `Z` of `D` with `Z × D_der ⟶ D` a central fppf cover
  obtain ⟨Z, D₀, i, d₀, -, -, hZ, hi, hic, hd₀, hepi⟩ :=
    reductiveCentralDerivedProduct F P.D hG
  let e := hd₀.isRepresentedBy.isoOfIsRepresentedBy hd.isRepresentedBy
  have he : e.hom ≫ Cv.d = d₀ := hd₀.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  have heq : subgroupProductMap i d₀ =
      (Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i Cv.d := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [Category.assoc (snd Z.X D₀.X), ← Grp.comp_hom_hom, he]
  have : Epi (subgroupProductMap i Cv.d) := by
    have : Epi ((Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i Cv.d) := heq ▸ hepi
    exact epi_of_epi (Z.X ◁ e.hom.hom.hom) _
  have hm := isCentralFppfCover_centralProduct hG hd hZ hic hi
  -- `Z` lies in the maximal torus `T*` of `D`, hence in `R`
  obtain ⟨f, hf⟩ := IsMaximalTorus.exists_factor_of_commute C.maximal.1 hZ i
    (fun U x y => commute_of_mem_center (hic U x) _)
  let iM : Z.toGrp ⟶ L.R := f ≫ L.tR
  have hiM : iM ≫ (L.l ≫ L.p) = i := by
    simp only [iM, Category.assoc, L.torus, hf]
  -- `R_sc` is the fibre product `D_SC ×_D R`
  let SI := subgroupIntersection (Cv.πD ≫ Cv.d) (L.l ≫ L.p)
  let fst' := subgroupIntersectionFst (Cv.πD ≫ Cv.d) (L.l ≫ L.p)
  let snd' := subgroupIntersectionSnd (Cv.πD ≫ Cv.d) (L.l ≫ L.p)
  have hcond : fst' ≫ Cv.πD ≫ Cv.d = snd' ≫ L.l ≫ L.p :=
    subgroupIntersection_condition (Cv.πD ≫ Cv.d) (L.l ≫ L.p)
  let e₁ : Cv.leviSc ⟶ SI := pullback.lift Cv.iR Cv.πR Cv.leviMap.symm
  have he₁f : e₁ ≫ fst' = Cv.iR := pullback.lift_fst _ _ _
  have he₁s : e₁ ≫ snd' = Cv.πR := pullback.lift_snd _ _ _
  have hle : SubgroupFunctor.range fst' ≤
      (SubgroupFunctor.range (L.l ≫ L.p)).comap (Cv.πD ≫ Cv.d) := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨y ≫ snd'.hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hcond]
  let e₂ : SI ⟶ Cv.leviSc := Cv.representsR.liftOfLE fst' hle
  have he₂ : e₂ ≫ Cv.iR = fst' := Cv.representsR.liftOfLE_comp fst' hle
  have he₁₂ : e₁ ≫ e₂ = 𝟙 _ := by
    apply SubgroupFunctor.IsRepresentedBy.hom_ext Cv.representsR
    rw [Category.assoc, he₂, he₁f, Category.id_comp]
  have he₂s : e₂ ≫ Cv.πR = snd' := by
    apply SubgroupFunctor.IsRepresentedBy.hom_ext
      (K := SubgroupFunctor.range (L.l ≫ L.p)) ⟨inferInstance, rfl⟩
    rw [Category.assoc, Cv.leviMap, ← Category.assoc, he₂, hcond]
  refine ⟨fun χ => ?_, fun χ hχ => ?_⟩
  · -- (a)
    obtain ⟨n, hn, χ', hχ'⟩ := exists_nsmul_eq_characterRestrict hπ Cv.d hic hm (L.l ≫ L.p)
      iM hiM (characterRestrict e₂ χ)
    refine ⟨n, hn, χ', ?_⟩
    rw [← he₁s, characterRestrict_comp, AddMonoidHom.comp_apply, ← hχ', map_nsmul,
      ← AddMonoidHom.comp_apply, ← characterRestrict_comp, he₁₂, characterRestrict_id,
      AddMonoidHom.id_apply]
  · -- (b)
    have h0 : characterRestrict snd' χ = 0 := by
      rw [← he₂s, characterRestrict_comp, AddMonoidHom.comp_apply, hχ, map_zero]
    exact exists_characterRestrict_eq_nsmul_of_preimage hπ Cv.d hic hm (L.l ≫ L.p) iM hiM χ h0

end Langlands.Endoscopy.Weighted
