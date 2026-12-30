import Langlands.Endoscopy.Weighted.FacetAlcoveLattice
import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity
import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison
import Langlands.Geometry.Building.ApartmentQuotientFactorization
import Langlands.Geometry.Building.KPFacetFixers
import Langlands.Geometry.Building.KPParahoricFixerComparison
import Langlands.Geometry.Building.SpecialPointGlobalFixedLocus
import Langlands.Geometry.Building.KPLieLatticeFacetSeparation

/-! # Normalizer representatives for two pointwise chart alcove fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj RationalLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v w c₁ c₂ : ToralPoint D ℚ} {W : Words I} {N : ℕ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {Bd : KPBuildingDatum C.G}
  {hP : Bd.base.SatisfiesApartmentAxioms} {x₁ x₂ : Bd.base.Apartment}
  {d : rationalPoints C.G}

namespace Chart

/-- A bounded stabilizer fixes the chart position determined by its Lie lattices. -/
theorem KPLatticeAt.fixes_of_mem_compactStabilizer (hx : C.KPLatticeAt Bd hP v x₁ d)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (hC : C.Realizes t) (hv : t.Position v)
    {g : rationalPoints C.G} (hg : g ∈ Bd.base.compactStabilizer (d • Bd.base.apartmentMap x₁)) :
    C.Fixes v g := by
  obtain ⟨hker, hfix⟩ := Bd.base.toValuationBuildingData.mem_compactStabilizer.mp hg
  refine (FixesRational.fixesRational hN hD hw hC hv g).mpr
    ⟨(FixerTopology.valuationHeight_eq_zero_iff C.G g).mpr hker, ?_⟩
  intro q X
  have hL : (kpLieFiltration Bd hP).IsAdjointCompatible :=
    lieFiltrationData_isAdjointCompatible Bd.base hP
  have hmem (Y : RationalLie.Space C.G) :
      C.splitBound v q (GeometricLie.extend (SeparableClosure F) C.G Y).val ↔
        (GenericLie.equiv 𝒪[F] C.G).symm Y ∈
          (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL
            (d • Bd.base.apartmentMap x₁) q := by
    rw [hx q Y, lieFiltrationOnBuilding_smul_apartmentMap, mem_map_genericAdjoint]
  have hmap := map_adjoint_lieFiltrationOnBuilding hL g (d • Bd.base.apartmentMap x₁) q
  rw [hfix] at hmap
  rw [hmem, hmem, genericEquiv_symm_smul]
  constructor
  · intro h
    rw [← hmap, mem_map_genericAdjoint, genericAdjoint_inv_apply] at h
    exact h
  · intro h
    rw [← hmap]
    exact Submodule.mem_map_of_mem h

/-- When the apartment translation is the same, equality of the two chart lattices
at any depth descends to equality of the corresponding apartment lattices. -/
theorem KPLatticeAt.lieFiltrationReal_eq_of_lattice_eq
    (hx : C.KPLatticeAt Bd hP v x₁ d) (hy : C.KPLatticeAt Bd hP w x₂ d)
    (f : C.Coordinates) {q : ℚ} (h : f.lattice v q = f.lattice w q) :
    (kpLieFiltration Bd hP).lieFiltrationReal x₁ q =
      (kpLieFiltration Bd hP).lieFiltrationReal x₂ q := by
  apply Submodule.ext
  intro X
  have hmem (Y : RationalLie.Space C.G) :
      GenericLie.adjoint 𝒪[F] d⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm Y) ∈
        (kpLieFiltration Bd hP).lieFiltrationReal x₁ q ↔
      GenericLie.adjoint 𝒪[F] d⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm Y) ∈
        (kpLieFiltration Bd hP).lieFiltrationReal x₂ q := by
    rw [← hx q Y, ← hy q Y, f.splitBound_iff, f.splitBound_iff, h]
  simpa only [LinearEquiv.symm_apply_apply, genericAdjoint_inv_apply] using
    hmem (GenericLie.equiv 𝒪[F] C.G (GenericLie.adjoint 𝒪[F] d X))

/-- All positions for the transport have their rational chart lattices
realized in the same translate of the distinguished apartment. The point
in that apartment may depend on the position. -/
def HasTranslatedKPLattices (C : Chart R P) (Bd : KPBuildingDatum C.G)
    (hP : Bd.base.SatisfiesApartmentAxioms) (t : Transport R k) (d : rationalPoints C.G) : Prop :=
  ∀ v, t.Position v → ∃ x : Bd.base.Apartment, C.KPLatticeAt Bd hP v x d

/-- The sharp fixer of the representative of an alcove point fixes the
whole chart alcove after conjugation by the common translation. -/
theorem KPLatticeAt.conj_mem_alcoveFixer (hx : C.KPLatticeAt Bd hP c₁ x₁ d)
    (f : C.Coordinates) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (hC : C.Realizes t)
    (hc : t.Position c₁)
    (hlat : C.HasTranslatedKPLattices Bd hP t d)
    {p : rationalPoints C.G} (hp : p ∈ Bd.base.sharpFixer {x₁}) :
    d * p * d⁻¹ ∈ C.alcoveFixer t c₁ := by
  apply mem_alcoveFixer_iff.mpr
  intro v hv hcv
  obtain ⟨y, hy⟩ := hlat v hv
  obtain ⟨ε, hε, heq⟩ := f.lattice_eq_of_sameAlcove hC hc hv hcv
  have hxy : AffineRootSystem.facetRel Bd.base.affineRoots x₁ y := by
    refine ParahoricBuildingData.facetRel_of_lieFiltrationReal_eq_small
      Langlands.Geometry.Building.centralizerModel affineRootGroupModel minimalCongruentOrder
      hP hε fun q hq hqε => ?_
    exact hx.lieFiltrationReal_eq_of_lattice_eq hy f (heq q hq hqε)
  have hsharp : p ∈ Bd.base.sharpFixer (AffineRootSystem.facet Bd.base.affineRoots x₁) := by
    change p ∈ Bd.base.apartment.sharpFixer (AffineRootSystem.facet Bd.base.affineRoots x₁)
    rw [hP.sharpFixer_eq_of_subset_facet (AffineRootSystem.mem_facet_self _ x₁)
      (Set.Subset.refl _)]
    exact hp
  apply hy.fixes_of_mem_compactStabilizer hN hD hw hC hv
  apply Bd.base.toValuationBuildingData.conj_mem_compactStabilizer
  exact Bd.base.toValuationBuildingData.sharpFixer_le_compactStabilizer hP.topologyCompatible
    (AffineRootSystem.mem_facet.mpr hxy) hsharp

/-- Two pointwise alcove fixers admit normalizer representatives for all double
cosets, given a common translated apartment for the chart lattices and the
comparison of its normalizer with the chart normalizer. -/
theorem normalizer_cover (f : C.Coordinates) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (hC : C.Realizes t)
    (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (hcommon : Bd.base.toValuationBuildingData.HasCommonApartments)
    (hnorm : ∀ n : normalizerPoints Bd.base.i, C.NormalizesSplitTorus (d * n.val * d⁻¹))
    (hlat : C.HasTranslatedKPLattices Bd hP t d)
    (g : rationalPoints C.G) :
    ∃ h : rationalPoints C.G, C.NormalizesSplitTorus h ∧
      ∃ a ∈ C.alcoveFixer t c₁, ∃ b ∈ C.alcoveFixer t c₂, g = a * h * b := by
  obtain ⟨x, hx⟩ := hlat c₁ hc₁.1
  obtain ⟨y, hy⟩ := hlat c₂ hc₂.1
  obtain ⟨p, hp, n, q, hq, heq⟩ :=
    (ApartmentQuotient.hasCommonTranslatedApartment_iff_factorization
      Bd.base.apartment.sharpFixerFamily).mp hcommon x y (d⁻¹ * g * d)
  refine ⟨_, hnorm n, _, hx.conj_mem_alcoveFixer f hN hD hw hC hc₁.1 hlat hp,
    _, hy.conj_mem_alcoveFixer f hN hD hw hC hc₂.1 hlat hq, ?_⟩
  calc
    g = d * (d⁻¹ * g * d) * d⁻¹ := by group
    _ = _ := by rw [heq]; group

end Chart
end Langlands.Endoscopy.Weighted.Facet
