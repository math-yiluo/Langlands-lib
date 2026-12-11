import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.Geometry.Building.KPCoverImageReduction
import Langlands.GroupScheme.Derived.RepresentabilityProof

/-! # Characters of a central torus are restricted from the group up to a multiple -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open CoverPreimage

section General

variable {S : Scheme.{u}}

/-- The first inclusion of a product followed by the first projection is the identity. -/
theorem prodInl_fst (A B : GroupScheme S) : prodInl A B ≫ fst A B = 𝟙 A := by
  apply hom_ext_points
  intro T y
  rw [Grp.comp_hom_hom, ← Category.assoc, prodInl, comp_homOfPoints, Grp.fst_hom_hom,
    Grp.id_hom_hom, Category.comp_id]
  exact congrArg Prod.fst ((productPointsEquiv A B T).apply_symm_apply (y, 1))

/-- The multiplication map of two subgroups stays an epimorphism when the first subgroup is
replaced by a larger one through which it factors. -/
theorem epi_subgroupProductMap_of_factor {G D Z₀ Z : GroupScheme S} {i₀ : Z₀ ⟶ G}
    {i : Z ⟶ G} (d : D ⟶ G) (l : Z₀ ⟶ Z) (hl : l ≫ i = i₀)
    [Epi (subgroupProductMap i₀ d)] : Epi (subgroupProductMap i d) := by
  have heq : subgroupProductMap i₀ d = (l.hom.hom ▷ D.X) ≫ subgroupProductMap i d := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerRight_fst,
      whiskerRight_snd]
    rw [Category.assoc (fst Z₀.X D.X), ← Grp.comp_hom_hom, hl]
  have : Epi ((l.hom.hom ▷ D.X) ≫ subgroupProductMap i d) := heq ▸ inferInstance
  exact epi_of_epi (l.hom.hom ▷ D.X) _

end General

variable {k : Type u} [Field k] {G D : GroupScheme (Spec (CommRingCat.of k))}
  {Z : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The scheme-theoretic centre and the derived subgroup of a connected reductive group
generate it: their multiplication map is an epimorphism of schemes. -/
theorem epi_subgroupProductMap_center (hG : IsConnectedReductive G) {d : D ⟶ G}
    (hd : IsDerivedSubgroup d) {i : Z.toGrp ⟶ G} (hi : IsSchemeTheoreticCenter i) :
    Epi (subgroupProductMap i d) := by
  obtain ⟨Z₀, D₀, i₀, d₀, -, -, -, -, hic₀, hd₀, hepi⟩ := reductiveCentralDerivedProduct k G hG
  let e := hd₀.isRepresentedBy.isoOfIsRepresentedBy hd.isRepresentedBy
  have he : e.hom ≫ d = d₀ := hd₀.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  have heq : subgroupProductMap i₀ d₀ = (Z₀.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i₀ d := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [Category.assoc (snd Z₀.X D₀.X), ← Grp.comp_hom_hom, he]
  have : Epi (subgroupProductMap i₀ d) := by
    have : Epi ((Z₀.X ◁ e.hom.hom.hom) ≫ subgroupProductMap i₀ d) := heq ▸ hepi
    exact epi_of_epi (Z₀.X ◁ e.hom.hom.hom) _
  have hle : SubgroupFunctor.range i₀ ≤ center G :=
    (isCentral_iff_range_le_center i₀).1 hic₀
  exact epi_subgroupProductMap_of_factor d (hi.isRepresentedBy.liftOfLE i₀ hle)
    (SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _)

/-- **Characters of the centre.** If `i : Z ⟶ G` is the scheme-theoretic centre of a connected
reductive group and `Z` is a torus, a positive multiple of every rational character of `Z` is
the restriction of a rational character of `G`. -/
theorem exists_nsmul_eq_characterRestrict_center (hG : IsConnectedReductive G)
    {i : Z.toGrp ⟶ G} (hi : IsSchemeTheoreticCenter i) (hZ : IsTorus Z.toGrp)
    (ν : rationalCharacters Z.toGrp) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : rationalCharacters G, n • ν = characterRestrict i χ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨D, d, -, -, hd⟩ := derivedSubgroupRepresentability k G
  have : Epi (subgroupProductMap i d) := epi_subgroupProductMap_center hG hd hi
  have hic := hi.isCentral
  have hm := isCentralFppfCover_centralProduct hG hd hZ hic hi.1
  have := hm.quasiCompact
  have := hm.flat
  have := hm.surjective
  obtain ⟨N, hN, hNx⟩ := hm.exponent
  obtain ⟨χ, hχ⟩ := exists_characterRestrict_eq_nsmul_of_fpqc (centralProduct i d hic) N hNx
    (characterRestrict (fst Z.toGrp D) ν)
  refine ⟨N, hN, χ, ?_⟩
  have hinl : prodInl Z.toGrp D ≫ centralProduct i d hic = i := prodInl_prodHom _ _ _
  rw [← hinl, characterRestrict_comp, AddMonoidHom.comp_apply, hχ, map_nsmul,
    ← AddMonoidHom.comp_apply, ← characterRestrict_comp, prodInl_fst, characterRestrict_id,
    AddMonoidHom.id_apply]

/-- A point of the centre whose image in `G(k)` has unit character valuations has unit
character valuations itself. -/
theorem characterValuationKernel_comap_center_le (hG : IsConnectedReductive G)
    {i : Z.toGrp ⟶ G} (hi : IsSchemeTheoreticCenter i) (hZ : IsTorus Z.toGrp)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation k Γ₀) :
    (Geometry.Building.characterValuationKernel v G).comap (rationalPoints.map i) ≤
      Geometry.Building.characterValuationKernel v Z.toGrp :=
  Geometry.Building.comap_characterValuationKernel_le_of_nsmul v
    (exists_nsmul_eq_characterRestrict_center hG hi hZ)

end Langlands.GroupScheme
