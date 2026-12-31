import Langlands.Endoscopy.Weighted.FacetToralDescentKP
import Langlands.Endoscopy.Weighted.FacetTameSplitPointProof
import Langlands.Endoscopy.Weighted.FacetAffinePosition
import Langlands.Endoscopy.Weighted.FacetApartmentConjugator
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Geometry.Building.KPLieLatticeConvex

/-! # Integral toral vectors along a tame apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

namespace ToralDescent

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (M : Chart S P)
  {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra F l] (j : l →ₐ[F] SeparableClosure F)
  (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid) (hU : 𝔅.SatisfiesUnramifiedDescent)

local notation "Ω" => SeparableClosure F
local notation "Bd" => 𝔅.buildingData F M.G M.redG

private theorem exists_fixer (hM : M.MaxApartment) :
    ∃ m : rationalPoints M.G, ∀ (s : rationalPoints (Bd).S.toGrp) (X : ToralPoint D Ω),
      M.geometricAdjoint (rationalPoints.map (Bd).i s)
        (M.geometricAdjoint m⁻¹ (M.expand (X, 0))) =
          M.geometricAdjoint m⁻¹ (M.expand (X, 0)) := by
  obtain ⟨T, hT, a, ha, hs⟩ := hM
  obtain ⟨m, f, hf⟩ := (maximalSplitTorusConjugacy F M.G M.redG).1
    (Bd).S T (Bd).i a (Bd).isMaximalSplitTorus ha
  refine ⟨m, fun s X => ?_⟩
  let t := rationalPoints.map f.hom s
  have he : m * rationalPoints.map (Bd).i s * m⁻¹ = rationalPoints.map a t := by
    have h := congrArg (fun φ => rationalPoints.map φ s) hf
    simp only [rationalPoints.map_comp_apply, rationalPoints_map_innerIso] at h
    exact h
  obtain ⟨b, hb⟩ := hs (Lie.affineMap T.toGrp (Algebra.ofId F Ω)
    (AffineWeil.sectionsCoeffEquiv F T.toGrp t))
  have hb' : Lie.affineMap M.G (Algebra.ofId F Ω)
      (AffineWeil.sectionsCoeffEquiv F M.G (rationalPoints.map a t)) = M.point b := by
    refine Eq.trans ?_ hb
    apply Over.OverMorphism.ext
    change algebraBaseMap F Ω ≫ (AffineWeil.sectionsCoeffEquiv F M.G
      (rationalPoints.map a t)).left =
        (algebraBaseMap F Ω ≫ (AffineWeil.sectionsCoeffEquiv F T.toGrp t).left) ≫ a.hom.hom.left
    simp only [AffineWeil.sectionsCoeffEquiv_left, rationalPoints.map_apply, Over.comp_left,
      Category.assoc]
  rw [← Module.End.mul_apply, ← map_mul,
    show rationalPoints.map (Bd).i s * m⁻¹ = m⁻¹ * rationalPoints.map a t by rw [← he]; group,
    map_mul, Module.End.mul_apply]
  congr 1
  simp only [Chart.geometricAdjoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hb',
    M.adjoint_point_expand, Pi.zero_apply, mul_zero]
  rfl

private theorem apartment_mem {e : ℕ}
    {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l M.G M.redG)}
    {emb : 𝔅.building F M.G M.redG → 𝔅.baseChangeBuilding F l M.G M.redG}
    (hemb : 𝔅.IsTameDescentEmbedding F l M.G M.redG e ρ emb)
    {Z : GenericLie 𝒪[l] (baseChanged F l M.G)}
    (hfix : ∀ s : rationalPoints (Bd).S.toGrp,
      M.geometricAdjoint (rationalPoints.map (Bd).i s) (geometric M j Z) = geometric M j Z)
    (hne : ∃ y, Z ∈ atZero M 𝔅 hV hU (emb y)) (x : (Bd).Apartment) :
    Z ∈ atZero M 𝔅 hV hU (emb ((Bd).apartmentMap x)) := by
  let Y : Set (Bd).ReducedBuilding := {y | Z ∈ atZero M 𝔅 hV hU (emb y)}
  have hB := hV F M.G M.redG
  refine (𝔅.datum F M.G M.redG).base.apartmentMap_mem_of_torus_invariant_convex Y ?_ ?_
    hB.affineRootSystem.apartmentAxioms hB.boundedSubgroups hne x
  · intro s y hy
    have he : GenericLie.adjoint 𝒪[l] (rationalExtend F l M.G (rationalPoints.map (Bd).i s)) Z =
        Z := by
      apply (lieAlongEmbedding_injective M.G j).comp
        (GenericLie.equiv 𝒪[l] (baseChanged F l M.G)).injective
      exact (geometric_adjoint M j _ Z).trans (hfix s)
    change Z ∈ atZero M 𝔅 hV hU (emb (rationalPoints.map (Bd).i s • y))
    rw [hemb.equivariant, ← he]
    exact adjoint_mem M 𝔅 hV hU _ hy
  · intro g a b ha hb t ht
    obtain ⟨h, _, f, _, hf, _⟩ := hemb.apartments g
    simp only [ValuationBuildingData.translatedApartmentMap] at hf
    change Z ∈ atZero M 𝔅 hV hU (emb (g • (Bd).apartmentMap a)) at ha
    change Z ∈ atZero M 𝔅 hV hU (emb (g • (Bd).apartmentMap b)) at hb
    change Z ∈ atZero M 𝔅 hV hU (emb (g • (Bd).apartmentMap _))
    rw [hf] at ha hb
    rw [hf, AffineMap.apply_lineMap]
    let hG := isConnectedReductive_baseChanged F l M.G M.redG
    let hP := (hV l (baseChanged F l M.G) hG).affineRootSystem.apartmentAxioms
    let L := kpLieFiltration (𝔅.datum l (baseChanged F l M.G) hG) hP
    exact L.isChartConvex_mem_lieFiltrationOnBuilding hP
      (kpAdjointCompatible 𝔅 hV hU l _ hG hP) Z 0 h (f a) (f b) ha hb t ht

end ToralDescent

open ToralDescent

/-- A single rational conjugation places all integral cocharacters in the
depth-zero lattice over the image of any point of the ground apartment. -/
theorem facetTameToralLattice : FacetTameToralLatticeStatement.{i,x,y,r,u} := by
  intro D S U k _ _ N hp hr F _ _ _ _ A B P M W t hn ht hM 𝔅 hV hU l _ _ _ _ _ _ _
    e j hval he he' hrat ρ hρ emb hemb x
  obtain ⟨v, hv⟩ := ht.exists_position hp hr hn
  let hG := isConnectedReductive_baseChanged F l M.G M.redG
  let hP := (hV l (baseChanged F l M.G) hG).affineRootSystem.apartmentAxioms
  obtain ⟨y, hy, hlat⟩ := facetTameSplitFixedPoint_of_fullLattice kpLieGaloisTransport
    (facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices)
    𝔅 hV hU hp hr hn ht hv l e j hval he he' hrat ρ hρ hP (kpAdjointCompatible 𝔅 hV hU l _ hG hP)
  obtain ⟨yF, rfl⟩ : y ∈ Set.range emb := by rw [hemb.range_eq]; exact hy
  obtain ⟨m, hm⟩ := exists_fixer M 𝔅 hM
  obtain ⟨c, hc⟩ := facetChevalleyDescent hp hr hn l j hval hrat (hrat.torus hp hr ht)
  refine ⟨m, fun cochar => ?_⟩
  let X := (Algebra.linearMap ℤ (SeparableClosure F)).comp cochar
  let Z := c.expand ((Algebra.linearMap ℤ l).comp cochar) 0
  have hZ : geometric M j Z = M.expand (X, 0) := by
    change lieAlongEmbedding M.G j (c.expand _ _) = _
    rw [hc]
    congr 2
    · ext χ
      simp [X]
    · ext
      simp
  have hz : Z ∈ atZero M 𝔅 hV hU (emb yF) := by
    have h := hlat 0 Z
    rw [Rat.cast_zero, mul_zero] at h
    apply h.mp
    change M.splitBound v 0 (geometric M j Z)
    rw [hZ, Chart.splitBound, LinearEquiv.symm_apply_apply]
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · simpa [X] using FixesRational.addValuation_intCast_nonneg (F := F) (cochar χ)
    · simp
  let Z' := GenericLie.adjoint 𝒪[l] (rationalExtend F l M.G m⁻¹) Z
  have hZ' : geometric M j Z' = M.geometricAdjoint m⁻¹ (M.expand (X, 0)) := by
    unfold Z'
    rw [geometric_adjoint, hZ]
  refine ⟨Z', apartment_mem M j 𝔅 hV hU hemb ?_ ⟨m⁻¹ • yF, ?_⟩ x, hZ'⟩
  · intro s
    rw [hZ']
    exact hm s X
  · rw [hemb.equivariant]
    exact adjoint_mem M 𝔅 hV hU _ hz

end Langlands.Endoscopy.Weighted.Facet
