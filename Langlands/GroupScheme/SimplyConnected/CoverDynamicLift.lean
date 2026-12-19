import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralizer
import Langlands.GroupScheme.Dynamic.PositivePowers
import Langlands.GroupScheme.Dynamic.CentralKernelIndependence
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.CentralIsogeny.TorusCentralizerReflection
import Langlands.GroupScheme.Rational.GenericCentralizerReduction
import Langlands.GroupScheme.Dynamic.NormalizedLimits

/-! # Dynamic subgroups of lifts of cocharacters to a simply connected cover

Let `G` be a connected reductive group over a field, `d : D ⟶ G` its derived subgroup and
`π : C ⟶ D` a central isogeny. Every cocharacter `χ` of `G` has a positive power that agrees,
up to a central factor, with the image of a cocharacter `Ψ` of `C`; the dynamic centralizer and
the dynamic unipotent subgroup of `Ψ ≫ π ≫ d` are those of `χ`
(`CoverPreimage.exists_cover_cocharacter_dynamic_of_isConnectedReductive`). When `C` is the
simply connected cover of `D` and the centralizer of `χ` is `R`, the lift factors through the
preimage `R_sc` of `R` in `C` and has centralizer `R_sc`
(`CoverPreimage.exists_preimage_cocharacter`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace Dynamic

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- Two cocharacters differing by a central factor have the same conjugation orbits. -/
theorem orbit_eq_of_hom_eq_mul_central (χ ψ : (Gm S).toGrp ⟶ G) (c : (Gm S).X ⟶ G.X)
    (hc : ∀ (V : Over S) (t : V ⟶ (Gm S).X), t ≫ c ∈ (center G).carrier V)
    (hψ : ψ.hom.hom = c * χ.hom.hom) {T : Over S} (g : T ⟶ G.X) :
    orbit ψ g = orbit χ g := by
  unfold orbit
  rw [hψ, MonObj.comp_mul]
  have h := commute_of_mem_center (hc _ (snd T (Gm S).X))
    ((snd T (Gm S).X ≫ χ.hom.hom) * (fst T (Gm S).X ≫ g) * (snd T (Gm S).X ≫ χ.hom.hom)⁻¹)
  calc (snd T (Gm S).X ≫ c) * (snd T (Gm S).X ≫ χ.hom.hom) * (fst T (Gm S).X ≫ g) *
        ((snd T (Gm S).X ≫ c) * (snd T (Gm S).X ≫ χ.hom.hom))⁻¹ =
        (snd T (Gm S).X ≫ c) * ((snd T (Gm S).X ≫ χ.hom.hom) * (fst T (Gm S).X ≫ g) *
          (snd T (Gm S).X ≫ χ.hom.hom)⁻¹) * (snd T (Gm S).X ≫ c)⁻¹ := by group
    _ = _ := by rw [h.eq, mul_inv_cancel_right]

/-- Two cocharacters differing by a central factor have the same dynamic centralizer. -/
theorem centralizer_eq_of_hom_eq_mul_central (χ ψ : (Gm S).toGrp ⟶ G) (c : (Gm S).X ⟶ G.X)
    (hc : ∀ (V : Over S) (t : V ⟶ (Gm S).X), t ≫ c ∈ (center G).carrier V)
    (hψ : ψ.hom.hom = c * χ.hom.hom) :
    centralizer ψ = centralizer χ := by
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro g
  simp only [mem_centralizer, orbit_eq_of_hom_eq_mul_central χ ψ c hc hψ]

/-- Two cocharacters differing by a central factor have the same dynamic unipotent
subgroup. -/
theorem unipotent_eq_of_hom_eq_mul_central (χ ψ : (Gm S).toGrp ⟶ G) (c : (Gm S).X ⟶ G.X)
    (hc : ∀ (V : Over S) (t : V ⟶ (Gm S).X), t ≫ c ∈ (center G).carrier V)
    (hψ : ψ.hom.hom = c * χ.hom.hom) :
    unipotent ψ = unipotent χ := by
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro g
  simp only [mem_unipotent, HasLimit, IsOrbitExtension,
    orbit_eq_of_hom_eq_mul_central χ ψ c hc hψ]

end Dynamic

namespace CoverPreimage

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  {Z : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "𝔾ₘ" => Gm (Spec (CommRingCat.of k))

/-- Multiplication by `n` on `𝔾ₘ` is the power map. -/
theorem multiplication_gm_eq_groupHom' (n : ℤ) :
    multiplication (𝔾ₘ).toGrp n =
      CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of k)) n) := by
  apply Grp.hom_ext
  rw [multiplication_hom,
    ← Category.id_comp (CommGroupScheme.groupHom (Gm.powerHom _ n)).hom.hom,
    Gm.powerHom_apply, Gm.comp_zsmul_id]

/-- Precomposing a cocharacter of an affine group with a positive power map does not change
its dynamic unipotent subgroup. -/
theorem unipotent_multiplication_comp [IsAffine G.X.left] (n : ℕ) (hn : 0 < n)
    (χ : (𝔾ₘ).toGrp ⟶ G) :
    Dynamic.unipotent (multiplication (𝔾ₘ).toGrp n ≫ χ) = Dynamic.unipotent χ := by
  rw [multiplication_gm_eq_groupHom']
  exact Dynamic.unipotent_precomp_power χ (by exact_mod_cast hn)

/-- Precomposing a cocharacter with a positive power map does not change its dynamic
centralizer. -/
theorem centralizer_multiplication_comp (n : ℕ) (hn : 0 < n) (χ : (𝔾ₘ).toGrp ⟶ G) :
    Dynamic.centralizer (multiplication (𝔾ₘ).toGrp n ≫ χ) = Dynamic.centralizer χ := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← torusCentralizer_gm_eq_dynamicCentralizer,
    torusCentralizer_multiplication_comp n hn]

/-- Up to a central factor and a positive power, every cocharacter of `G` comes from a
cocharacter `Ψ` of the cover `C`; in particular `Ψ ≫ π ≫ d` and `χ` have the same dynamic
centralizer and the same dynamic unipotent subgroup. -/
theorem exists_cover_cocharacter_dynamic [IsAffine G.X.left] (d : D ⟶ G) [Mono d.hom.hom]
    (π : C ⟶ D) (hπ : IsCentralIsogeny π) {i : Z.toGrp ⟶ G} (hic : IsCentral i)
    (hm : IsCentralFppfCover (centralProduct i d hic)) (χ : (𝔾ₘ).toGrp ⟶ G) :
    ∃ Ψ : (𝔾ₘ).toGrp ⟶ C, Dynamic.centralizer (Ψ ≫ π ≫ d) = Dynamic.centralizer χ ∧
      Dynamic.unipotent (Ψ ≫ π ≫ d) = Dynamic.unipotent χ := by
  obtain ⟨N, hNpos, hN⟩ := hm.exponent
  have := hm.quasiCompact
  have := hm.flat
  have := hm.surjective
  obtain ⟨Φ, hΦ⟩ := CentralPowerLift.exists_comp_eq_multiplication_comp
    (π := centralProduct i d hic) χ hm.central hN
  let ΦD : (𝔾ₘ).toGrp ⟶ D := Φ ≫ snd Z.toGrp D
  obtain ⟨N', hN'pos, hN'⟩ := hπ.exists_pow_eq_one_kernel
  obtain ⟨Ψ, hΨ⟩ := hπ.exists_comp_eq_multiplication_comp ΦD hN'
  refine ⟨Ψ, ?_⟩
  have e1 : Ψ ≫ π ≫ d = multiplication (𝔾ₘ).toGrp (2 * N' : ℕ) ≫ ΦD ≫ d := by
    rw [← Category.assoc, hΨ, Category.assoc]
  have hpos' : 0 < 2 * N' := by omega
  have hpos : 0 < 2 * N := by omega
  have hcen : ∀ (V : Over (Spec (CommRingCat.of k))) (t : V ⟶ (𝔾ₘ).X),
      t ≫ (Φ.hom.hom ≫ fst Z.X D.X ≫ i.hom.hom)⁻¹ ∈ (center G).carrier V := by
    intro V t
    rw [GrpObj.comp_inv, ← Category.assoc, ← Category.assoc]
    exact inv_mem (hic V _)
  have hmul : (ΦD ≫ d).hom.hom =
      (Φ.hom.hom ≫ fst Z.X D.X ≫ i.hom.hom)⁻¹ * (Φ ≫ centralProduct i d hic).hom.hom := by
    rw [Grp.comp_hom_hom Φ, comp_centralProduct, inv_mul_cancel_left]
    simp only [ΦD, Grp.comp_hom_hom, Grp.snd_hom_hom, Category.assoc]
  rw [e1, centralizer_multiplication_comp _ hpos', unipotent_multiplication_comp _ hpos',
    Dynamic.centralizer_eq_of_hom_eq_mul_central _ _ _ hcen hmul,
    Dynamic.unipotent_eq_of_hom_eq_mul_central _ _ _ hcen hmul, hΦ,
    centralizer_multiplication_comp _ hpos, unipotent_multiplication_comp _ hpos]
  exact ⟨rfl, rfl⟩

/-- For a connected reductive group `G` with derived subgroup `d : D ⟶ G` and a central
isogeny `π : C ⟶ D`, every cocharacter `χ` of `G` has, up to a central factor and a positive
power, a lift `Ψ` to `C` with the same dynamic centralizer and dynamic unipotent subgroup. -/
theorem exists_cover_cocharacter_dynamic_of_isConnectedReductive (hG : IsConnectedReductive G)
    {d : D ⟶ G} (hd : IsDerivedSubgroup d) (π : C ⟶ D) (hπ : IsCentralIsogeny π)
    (χ : (𝔾ₘ).toGrp ⟶ G) :
    ∃ Ψ : (𝔾ₘ).toGrp ⟶ C, Dynamic.centralizer (Ψ ≫ π ≫ d) = Dynamic.centralizer χ ∧
      Dynamic.unipotent (Ψ ≫ π ≫ d) = Dynamic.unipotent χ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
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
  exact exists_cover_cocharacter_dynamic d π hπ hic
    (isCentralFppfCover_centralProduct hG hd hZ hic hi) χ

/-- Let `π : C ⟶ D` and `d : D ⟶ G` exhibit `C` as the simply connected cover of the derived
group of `G`, let `χ` be a cocharacter of `G` whose centralizer is represented by `r : R ⟶ G`,
and let `rs : R_sc ⟶ C` represent the preimage of `R` in `C`. Then some cocharacter `ν` of
`R_sc` has centralizer `R_sc` in `C`, and `ν ≫ rs ≫ π ≫ d` has the same dynamic unipotent
subgroup as `χ`. -/
theorem exists_preimage_cocharacter {R Rs : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π) (χ : (𝔾ₘ).toGrp ⟶ G)
    {r : R ⟶ G} (hr : (Dynamic.centralizer χ).IsRepresentedBy r) {rs : Rs ⟶ C}
    (hrs : ((SubgroupFunctor.range r).comap (π ≫ d)).IsRepresentedBy rs) :
    ∃ ν : (𝔾ₘ).toGrp ⟶ Rs, (Dynamic.centralizer (ν ≫ rs)).IsRepresentedBy rs ∧
      Dynamic.unipotent (ν ≫ rs ≫ π ≫ d) = Dynamic.unipotent χ := by
  have hd := h.isDerivedSubgroup
  have hπ := h.isSimplyConnectedCover.isCentralIsogeny
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  obtain ⟨Ψ, hZ, hU⟩ :=
    exists_cover_cocharacter_dynamic_of_isConnectedReductive h.isConnectedReductive hd π hπ χ
  have hZΨ : Dynamic.centralizer Ψ = (SubgroupFunctor.range r).comap (π ≫ d) := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer,
      ← hπ.torusCentralizer_comap isSplitTorus_gm.isTorus Ψ,
      torusCentralizer_gm_eq_dynamicCentralizer, Dynamic.centralizer_eq_comap_of_mono (Ψ ≫ π) d,
      Category.assoc, hZ, hr.2, SubgroupFunctor.comap_comp]
  obtain ⟨ν, hν⟩ := hrs.exists_comp_eq Ψ (by
    rw [← hZΨ]
    exact Dynamic.range_le_centralizer Ψ)
  refine ⟨ν, ?_, ?_⟩
  · rw [hν, hZΨ]
    exact hrs
  · rw [← Category.assoc, hν, hU]

end CoverPreimage

end Langlands.GroupScheme
