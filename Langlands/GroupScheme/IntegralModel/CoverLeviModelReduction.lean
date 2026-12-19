import Langlands.GroupScheme.IntegralModel.CoverLeviModelReductionStatement
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralizer
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedGeometricReduction
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.GenericCentralizerReduction
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Models of the preimages of Levi subgroups in the simply connected cover

This module proves `CoverLeviModelReductionStatement`: `CoverLeviModelStatement` follows from
`SimplyConnectedCoverModelStatement` (a reductive model of the simply connected cover with the
right integral points and a torus model) and `TorusCentralizerTorusModelStatement` (reductive
models of split-torus centralizers containing the torus model), since the preimage in the cover
of the centralizer of a split torus is the centralizer of a cocharacter of the cover.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open CoverPreimage

/-- A subgroup functor represented by `i ≫ j`, with `j` a monomorphism, pulls back along `j` to
the subgroup functor represented by `i`. -/
theorem SubgroupFunctor.IsRepresentedBy.comap_of_comp_mono {S : Scheme.{u}} {G H K : GroupScheme S}
    {P : SubgroupFunctor G} {i : H ⟶ K} {j : K ⟶ G} [Mono j.hom.hom]
    (h : P.IsRepresentedBy (i ≫ j)) : (P.comap j).IsRepresentedBy i := by
  have hm : Mono (i.hom.hom ≫ j.hom.hom) := h.1
  refine ⟨mono_of_mono _ j.hom.hom, ?_⟩
  ext U x
  rw [SubgroupFunctor.mem_comap, ← h.2, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, (cancel_mono j.hom.hom).mp ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact hy

/-- **The preimage of a split-torus centralizer in the simply connected cover is the
centralizer of a cocharacter.** For a simply connected cover `π : C ⟶ D` of the derived subgroup
`d : D ⟶ G` of a connected reductive group and a homomorphism `a : A ⟶ G` from a split torus,
there is a cocharacter `Ψ` of `C` with `Z_C(Ψ) = (π ≫ d)⁻¹ Z_G(A)`. -/
theorem exists_cocharacter_torusCentralizer_eq_comap {k : Type u} [Field k]
    {G D C : GroupScheme (Spec (CommRingCat.of k))} (d : D ⟶ G) (π : C ⟶ D)
    (hdπ : IsSimplyConnectedDerivedCover d π)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (hA : IsSplitTorus A.toGrp)
    (a : A.toGrp ⟶ G) :
    ∃ Ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ C,
      torusCentralizer Ψ = (torusCentralizer a).comap (π ≫ d) := by
  have hG := hdπ.isConnectedReductive
  have hd := hdπ.isDerivedSubgroup
  have hπ : IsCentralIsogeny π := hdπ.isSimplyConnectedCover.isCentralIsogeny
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  obtain ⟨Z, D₀, i, d₀, -, -, hZ, hi, hic, hd₀, hepi⟩ := reductiveCentralDerivedProduct k G hG
  let e := hd₀.isRepresentedBy.isoOfIsRepresentedBy hd.isRepresentedBy
  have he : e.hom ≫ d = d₀ := hd₀.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  have heq : subgroupProductMap i d₀ = (Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i d := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [Category.assoc (snd Z.X D₀.X), ← Grp.comp_hom_hom, he]
  have : Epi (subgroupProductMap i d) := by
    have : Epi ((Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i d) := heq ▸ hepi
    exact epi_of_epi (Z.X ◁ e.hom.hom.hom) _
  have hm := isCentralFppfCover_centralProduct hG hd hZ hic hi
  let χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G :=
    CommGroupScheme.groupHom (centralizingCocharacter hA a) ≫ a
  have hχ : torusCentralizer χ = torusCentralizer a := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact centralizingCocharacter_spec hA a
  obtain ⟨Ψ, hΨ⟩ := exists_cover_cocharacter d π hπ hic hm χ
  have hT : IsTorus (Gm (Spec (CommRingCat.of k))).toGrp := isSplitTorus_gm.isTorus
  refine ⟨Ψ, ?_⟩
  rw [← hπ.torusCentralizer_comap hT Ψ, ← torusCentralizer_comp_comap_of_mono (Ψ ≫ π) d,
    ← SubgroupFunctor.comap_comp, Category.assoc, hΨ, hχ]

/-- **Models of the preimages of Levi subgroups in the simply connected cover, from two model
inputs.** The model `𝒮` of `D_sc` and its torus model come from
`SimplyConnectedCoverModelStatement`; `L_sc` and `R_sc` are centralizers of cocharacters of
`D_sc`, so `TorusCentralizerTorusModelStatement` gives the model `ℒ` of `L_sc` inside `𝒮`,
containing the torus model, and then the model `ℛ` of `R_sc` inside `ℒ`. -/
theorem coverLeviModel_of_inputs (hA : SimplyConnectedCoverModelStatement.{u})
    (hC : TorusCentralizerTorusModelStatement.{u}) : CoverLeviModelStatement.{u} := by
  intro F _ _ _ _ D 𝒟 h𝒟 T t ht 𝒯 h𝒯 h𝒯hom Der Sc d π hdπ L l tL htL A hAs a hal R r tR htR
    B hBs b hbr Ls Rs ls rs hls hrs
  obtain ⟨𝒮, h𝒮, -, h𝒮lev, T', t', g, ht', htg, 𝒯', h𝒯', h𝒯'hom⟩ :=
    hA 𝒟 h𝒟 t ht 𝒯 h𝒯 h𝒯hom d π hdπ
  -- instances on the cover
  have hScred : IsConnectedReductive Sc :=
    hdπ.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom Sc.X.hom := hScred.isAffineHom
  have : Smooth Sc.X.hom := hScred.smooth
  have : Mono ls.hom.hom := hls.1
  -- `L_sc` and `R_sc` are centralizers of cocharacters of the cover
  obtain ⟨ΨL, hΨL⟩ := exists_cocharacter_torusCentralizer_eq_comap d π hdπ hAs (a ≫ l)
  obtain ⟨ΨR, hΨR⟩ := exists_cocharacter_torusCentralizer_eq_comap d π hdπ hBs (b ≫ r ≫ l)
  rw [← hal.2] at hΨL
  rw [← hbr.2] at hΨR
  have hlsΨ : (torusCentralizer ΨL).IsRepresentedBy ls := by rw [hΨL]; exact hls
  have hrsΨ : (torusCentralizer ΨR).IsRepresentedBy (rs ≫ ls) := by rw [hΨR]; exact hrs
  have hlsc : IsClosedSubgroup ls := isSplitTorus_gm.isClosedSubgroup_torusCentralizer ΨL hlsΨ
  -- the torus of the cover lies in `R_sc ⊆ L_sc`
  have hleR : SubgroupFunctor.range t' ≤ (SubgroupFunctor.range (r ≫ l)).comap (π ≫ d) := by
    intro U x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y ≫ (g ≫ tR).hom.hom, ?_⟩
    have h1 : t' ≫ π ≫ d = (g ≫ tR) ≫ r ≫ l := by
      rw [htg, Category.assoc, ← Category.assoc tR, htR, htL]
    have h2 := congrArg (fun φ => y ≫ φ.hom.hom) h1
    simp only [Grp.comp_hom_hom, Category.assoc] at h2 ⊢
    exact h2.symm
  obtain ⟨tRs, htRs⟩ := hrs.exists_comp_eq t' hleR
  have htLs : (tRs ≫ rs) ≫ ls = t' := by rw [Category.assoc]; exact htRs
  have htLsmax : IsMaximalTorus (tRs ≫ rs) :=
    IsMaximalTorus.of_comp hlsc (by rw [htLs]; exact ht')
  -- the cocharacters factor through `L_sc` and `R_sc`
  obtain ⟨aL, haL⟩ := hlsΨ.exists_comp_eq ΨL (range_le_torusCentralizer ΨL)
  obtain ⟨bR, hbR⟩ := hrsΨ.exists_comp_eq ΨR (range_le_torusCentralizer ΨR)
  -- the model of `L_sc`
  have hcentL : (torusCentralizer (aL ≫ ls)).IsRepresentedBy ls := by rw [haL]; exact hlsΨ
  obtain ⟨ℒ, hℒ, -, hℒlev, ⟨h𝒯'ℒ⟩⟩ :=
    hC 𝒮 h𝒮 t' ht' 𝒯' h𝒯' h𝒯'hom ls (tRs ≫ rs) htLs isSplitTorus_gm aL hcentL
  -- the model of `R_sc` inside `ℒ`
  have hcentR : (torusCentralizer (bR ≫ rs)).IsRepresentedBy rs := by
    rw [← torusCentralizer_comp_comap_of_mono (bR ≫ rs) ls, Category.assoc, hbR]
    exact hrsΨ.comap_of_comp_mono
  obtain ⟨ℛ, hℛ, hℛhom, hℛlev, -⟩ :=
    hC ℒ hℒ (tRs ≫ rs) htLsmax 𝒯' h𝒯' ⟨h𝒯'ℒ⟩ rs tRs rfl isSplitTorus_gm bR hcentR
  refine ⟨ℒ, ℛ, hℒ, hℛ, hℛhom, ?_, hℛlev⟩
  rw [← hℒlev, ← h𝒮lev, Subgroup.comap_comap]
  congr 1

/-- `CoverLeviModelStatement` follows from `SimplyConnectedCoverModelStatement` and
`TorusCentralizerTorusModelStatement`. -/
theorem coverLeviModelReduction : CoverLeviModelReductionStatement.{u} :=
  coverLeviModel_of_inputs

end Langlands.GroupScheme
