import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacters

/-! # Characters of a subgroup that are trivial on its preimage in a central cover

In the setting of `CoverPreimage.exists_nsmul_eq_characterRestrict`: a central fppf cover
`π : C ⟶ D` of a subgroup `d : D ⟶ G`, a central homomorphism `i : Z ⟶ G` from a commutative
group scheme with `Z × D ⟶ G` a central fppf cover, and a subgroup `j : M ⟶ G` through which
`i` factors. A rational character of `M` that is trivial on the preimage `C ×_G M` has a
positive multiple that is the restriction of a rational character of `G`. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.CoverPreimage

section General

variable {S : Scheme.{u}}

/-- Two rational characters are equal when they agree on all points. -/
theorem rationalCharacters_ext_points {G : GroupScheme S} {χ ψ : rationalCharacters G}
    (h : ∀ (T : Over S) (x : T ⟶ G.X), x ≫ χ.toMul.hom.hom = x ≫ ψ.toMul.hom.hom) :
    χ = ψ :=
  congrArg Additive.ofMul (hom_ext_points h)

/-- Restriction of rational characters along a homomorphism whose underlying morphism is an
epimorphism is injective. -/
theorem characterRestrict_injective_of_epi {H Q : GroupScheme S} (q : H ⟶ Q)
    [Epi q.hom.hom] : Function.Injective (characterRestrict q) := by
  intro χ ψ h
  have h' : q.hom.hom ≫ χ.toMul.hom.hom = q.hom.hom ≫ ψ.toMul.hom.hom := by
    have := congrArg (fun c : rationalCharacters H => c.toMul.hom.hom) h
    simpa only [characterRestrict_apply, Grp.comp_hom_hom] using this
  have h'' := (cancel_epi q.hom.hom).mp h'
  exact rationalCharacters_ext_points fun T x => by rw [h'']

/-- The underlying morphism of a central fppf cover is an epimorphism. -/
theorem _root_.Langlands.GroupScheme.IsCentralFppfCover.epi {H Q : GroupScheme S} {q : H ⟶ Q}
    (hq : IsCentralFppfCover q) : Epi q.hom.hom := by
  have := hq.quasiCompact
  have := hq.flat
  have := hq.surjective
  exact Over.epi_of_epi_left _

variable {G D C M : GroupScheme S} {Z : CommGroupScheme S}

/-- A rational character of `M` that is trivial on the preimage `C ×_G M` of `M` under a
central fppf cover `π : C ⟶ D` composed with `d` is trivial on the derived part `D ×_G M`. -/
theorem characterRestrict_snd_eq_zero {π : C ⟶ D} (hπ : IsCentralFppfCover π) (d : D ⟶ G)
    (j : M ⟶ G) [Mono j.hom.hom] (χ : rationalCharacters M)
    (hχ : characterRestrict (subgroupIntersectionSnd (π ≫ d) j) χ = 0) :
    characterRestrict (subgroupIntersectionSnd d j) χ = 0 := by
  have := (isCentralFppfCover_toDerivedPart hπ d (j := j)).epi
  apply characterRestrict_injective_of_epi (toDerivedPart π d j)
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, toDerivedPart_snd, hχ, map_zero]

/-- A rational character of `M` that is trivial on the part `D ×_G M` of `M` lying in `D` has
a positive multiple restricted from a rational character of `G`, when `G` is the image of a
central fppf cover `Z × D ⟶ G` whose central factor `Z` lies in `M`. -/
theorem exists_characterRestrict_eq_nsmul_of_derivedPart (d : D ⟶ G) [Mono d.hom.hom]
    {i : Z.toGrp ⟶ G} (hic : IsCentral i) (hm : IsCentralFppfCover (centralProduct i d hic))
    (j : M ⟶ G) [Mono j.hom.hom] (iM : Z.toGrp ⟶ M) (hiM : iM ≫ j = i)
    (χ : rationalCharacters M) (hχ : characterRestrict (subgroupIntersectionSnd d j) χ = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ ψ : rationalCharacters G, characterRestrict j ψ = n • χ := by
  let MD := subgroupIntersection d j
  let f₁ := subgroupIntersectionFst d j
  let f₂ := subgroupIntersectionSnd d j
  have hcond : f₁.hom.hom ≫ d.hom.hom = f₂.hom.hom ≫ j.hom.hom :=
    congrArg (fun r => r.hom.hom) (subgroupIntersection_condition d j)
  -- `χ` is trivial on the points of `D ×_G M`
  have hf₂ : ∀ (T : Over S) (z : T ⟶ MD.X), z ≫ f₂.hom.hom ≫ χ.toMul.hom.hom = 1 := by
    intro T z
    have h := congrArg (fun c : rationalCharacters MD => z ≫ c.toMul.hom.hom) hχ
    simp only [characterRestrict_apply, Grp.comp_hom_hom] at h
    rw [h]
    exact rationalCharacters.comp_zero z
  -- descend `N • (χ ∘ iM ∘ pr₁)` through the central product
  obtain ⟨N, hN, hNx⟩ := hm.exponent
  have := hm.quasiCompact
  have := hm.flat
  have := hm.surjective
  let ξ : rationalCharacters (Z.toGrp ⊗ D) :=
    characterRestrict (fst Z.toGrp D) (characterRestrict iM χ)
  obtain ⟨ψ, hψ⟩ := exists_characterRestrict_eq_nsmul_of_fpqc (centralProduct i d hic) N hNx ξ
  refine ⟨N, hN, ψ, ?_⟩
  -- compare after restriction along the epimorphism `Z × (D ×_G M) ⟶ M`
  let hicM := isCentral_of_comp_mono hic j iM hiM
  let ρ := restrictedProduct d j iM hicM
  have := (isCentralFppfCover_restrictedProduct i d hic hm j iM hiM).epi
  apply characterRestrict_injective_of_epi ρ
  apply rationalCharacters_ext_points
  intro T x
  have hψx : ∀ y : T ⟶ (Z.toGrp ⊗ D).X,
      y ≫ (centralProduct i d hic).hom.hom ≫ ψ.toMul.hom.hom =
        (y ≫ fst Z.X D.X ≫ iM.hom.hom ≫ χ.toMul.hom.hom) ^ N := by
    intro y
    have h := congrArg (fun c : rationalCharacters (Z.toGrp ⊗ D) => y ≫ c.toMul.hom.hom) hψ
    simp only [characterRestrict_apply, Grp.comp_hom_hom] at h
    rw [h, rationalCharacters.comp_nsmul]
    simp only [ξ, characterRestrict_apply, Grp.comp_hom_hom, Grp.fst_hom_hom]
  have hρ : x ≫ ρ.hom.hom =
      (x ≫ fst Z.X MD.X ≫ iM.hom.hom) * (x ≫ snd Z.X MD.X ≫ f₂.hom.hom) :=
    comp_centralProduct iM f₂ hicM x
  let y : T ⟶ (Z.toGrp ⊗ D).X := x ≫ (Z.X ◁ f₁.hom.hom)
  have hy : x ≫ ρ.hom.hom ≫ j.hom.hom = y ≫ (centralProduct i d hic).hom.hom := by
    rw [← Category.assoc, hρ, comp_centralProduct, MonObj.mul_comp]
    simp only [y, Category.assoc, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc]
    rw [← Grp.comp_hom_hom iM j, hiM, hcond]
  change x ≫ (ρ.hom.hom ≫ j.hom.hom ≫ ψ.toMul.hom.hom) =
    x ≫ ρ.hom.hom ≫ (N • χ).toMul.hom.hom
  have hy' : x ≫ ρ.hom.hom ≫ j.hom.hom ≫ ψ.toMul.hom.hom =
      y ≫ (centralProduct i d hic).hom.hom ≫ ψ.toMul.hom.hom := by
    have := congrArg (· ≫ ψ.toMul.hom.hom) hy
    simpa only [Category.assoc] using this
  rw [hy', hψx, ← Category.assoc x ρ.hom.hom, rationalCharacters.comp_nsmul, hρ, MonObj.mul_comp]
  simp only [y, Category.assoc, whiskerLeft_fst_assoc]
  rw [hf₂, MonObj.comp_one, mul_one]

/-- **Characters trivial on the preimage in a central cover.** Let `π : C ⟶ D` be a central
fppf cover, `d : D ⟶ G` and `j : M ⟶ G` monomorphic, `i : Z ⟶ G` central with
`Z × D ⟶ G` a central fppf cover, and `iM : Z ⟶ M` with `iM ≫ j = i`. Every rational
character of `M` whose restriction to the preimage `C ×_G M` is trivial has a positive
multiple that is the restriction along `j` of a rational character of `G`. -/
theorem exists_characterRestrict_eq_nsmul_of_preimage {π : C ⟶ D} (hπ : IsCentralFppfCover π)
    (d : D ⟶ G) [Mono d.hom.hom] {i : Z.toGrp ⟶ G} (hic : IsCentral i)
    (hm : IsCentralFppfCover (centralProduct i d hic)) (j : M ⟶ G) [Mono j.hom.hom]
    (iM : Z.toGrp ⟶ M) (hiM : iM ≫ j = i) (χ : rationalCharacters M)
    (hχ : characterRestrict (subgroupIntersectionSnd (π ≫ d) j) χ = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ ψ : rationalCharacters G, characterRestrict j ψ = n • χ :=
  exists_characterRestrict_eq_nsmul_of_derivedPart d hic hm j iM hiM χ
    (characterRestrict_snd_eq_zero hπ d j χ hχ)

end General

end Langlands.GroupScheme.CoverPreimage
