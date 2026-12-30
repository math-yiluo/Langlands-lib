import Langlands.Endoscopy.Weighted.FacetAnisotropicChartBounds
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetKPTame
import Langlands.Endoscopy.Weighted.SeparableLatticeStabilizerProof
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Langlands.Geometry.Building.RootFreeBuildingGeometry
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof
import Langlands.GroupScheme.Rational.CentralMaximalSplitParabolic
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement
import Langlands.GroupScheme.Rational.WeylTorusNorm

/-! # The Lie bounds of a chart anisotropic modulo the center -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 16000

section Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A central maximal split torus gives a single point in the reduced building. -/
private theorem unique_reduced_of_central
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (B : ValuationBuildingData G) (hc : IsCentral B.i) : Subsingleton B.ReducedBuilding := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hΦ : relativeRoots B.i = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun χ hχ => (mem_relativeRoots.mp hχ).1 ?_
    have hid : IsCentral (CommGroupScheme.groupHom (𝟙 B.S) ≫ B.i) := by
      change IsCentral (𝟙 B.S.toGrp ≫ B.i)
      rwa [Category.id_comp]
    simpa only [Category.id_comp] using
      root_restrict_eq_zero_of_isCentral B.i (𝟙 B.S) B.isMaximalSplitTorus.1.1 hid hχ
  have hn : normalizerPoints B.i = ⊤ := by
    apply top_unique
    intro g _
    apply centralizerPoints_le_normalizerPoints B.i
    rw [mem_centralizerPoints]
    exact hc.comp_innerIso_hom g
  have hA := B.apartment.subsingleton_apartment_of_relativeRoots_eq_empty hΦ
  obtain ⟨z⟩ := (inferInstance : Nonempty B.Apartment)
  have hfix : B.apartment.reducedFixer (B.apartmentMap z) = ⊤ := by
    rw [B.apartment.reducedFixer_apartmentMap_of_relativeRoots_eq_empty hΦ, hn]
  have hall (y : B.ReducedBuilding) : y = B.apartmentMap z := by
    obtain ⟨g, w, rfl⟩ := B.exists_smul_apartmentMap y
    rw [hA.elim w z]
    exact B.apartment.mem_reducedFixer.1 (hfix ▸ Subgroup.mem_top g)
  exact ⟨fun y z => (hall y).trans (hall z).symm⟩

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- The adjoint action of `g` stabilizes each geometric Lie bound at `v`.
This is the filtration clause of `Chart.Fixes`, without a height condition. -/
def Chart.PreservesSplitBounds (C : Chart R P) (v : ToralPoint D ℚ)
    (g : rationalPoints C.G) : Prop :=
  ∀ d X, C.splitBound v d (C.geometricAdjoint g X) ↔ C.splitBound v d X

/-- At a position, rational Lie vectors suffice to test preservation of all
geometric bounds by an element of arbitrary valuation height. -/
theorem Chart.preservesSplitBounds_iff_rational {C : Chart R P} {t : Transport R k}
    (hreal : C.Realizes t) {v : ToralPoint D ℚ} (hv : t.Position v)
    (g : rationalPoints C.G) :
    C.PreservesSplitBounds v g ↔ ∀ (d : ℚ) (X : RationalLie.Space C.G),
      C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (g • X)).val ↔
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val := by
  have geom (a : rationalPoints C.G)
      (ha : ∀ (d : ℚ) (X : RationalLie.Space C.G),
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val →
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (a • X)).val)
      (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))) (hY : C.splitBound v d Y) :
      C.splitBound v d (C.geometricAdjoint a Y) := by
    refine FixesRational.preserve hreal hv (fun W hW d' hWd => ?_) hY
    obtain ⟨X, hX⟩ := (GeometricLie.fixedEquiv (SeparableClosure F) C.G).surjective
      ⟨W, fun σ => hW σ⟩
    have hE : (GeometricLie.extend (SeparableClosure F) C.G X).val = W :=
      congrArg Subtype.val hX
    rw [← hE, ← Chart.extend_smul]
    exact ha d' X (by rw [hE]; exact hWd)
  constructor
  · intro h d X
    rw [Chart.extend_smul]
    exact h d _
  · intro h d Y
    refine ⟨fun hY => ?_, geom g (fun q X => (h q X).mpr) d Y⟩
    have hinv := geom g⁻¹ (fun q X hX => (h q (g⁻¹ • X)).mp (by rwa [smul_inv_smul])) d _ hY
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hinv

/-- Cocharacters of a maximal split torus in the chart produce invariant rational
directions. If every root vanishes there, this torus, and hence every maximal split
torus, is central. -/
theorem Chart.subsingleton_reducedBuilding_of_minimalRoots
    {C : Chart R P} {t : Transport R k} (ht : C.Realizes t)
    (hm : C.MaxApartment) (hmin : t.minimalRoots = R) (b : ValuationBuildingData C.G) :
    Subsingleton b.ReducedBuilding := by
  obtain ⟨S, _, s, hs, hpts⟩ := hm
  apply unique_reduced_of_central
  refine hs.isCentral_of_central_maximalSplitTorus ?_ C.redG b.isMaximalSplitTorus
  refine isCentral_of_forall_cocharacter hs.1.1 s fun ν => ?_
  let w := ((latticePairing S).flip ν).comp (C.restrict hs hpts)
  have hi := C.inApartment_restrict hs hpts ν
  have hdir : t.RationalDirection ((Algebra.linearMap ℤ ℚ).comp w) := by
    intro τ χ
    have he : w (t.weight τ χ) = w χ := hi.weight_transport ht τ χ
    exact congrArg (Algebra.linearMap ℤ ℚ) he
  apply (isCentral_iff_dynamicCentralizer_eq_top _).mpr
  refine hi.centralizer_eq_top fun a => ?_
  have ha : a.val ∈ t.minimalRoots := by rw [hmin]; exact a.property
  have hz := ha.2 _ hdir
  change (w (D.datum.root a) : ℚ) = 0 at hz
  change w (D.datum.root a) = 0
  exact_mod_cast hz

end Building

open private Langlands.Endoscopy.Weighted.SeparableStabilizer.extend_adjoint from
  Langlands.Endoscopy.Weighted.SeparableLatticeStabilizerProof

/-- The fixed point supplied by the tame splitting-field comparison descends to
the unique reduced building point. Its Lie lattices are therefore invariant
under the full group of rational points. -/
theorem anisotropicChartBounds_of_tameSplit
    (hS : FacetTameSplitLatticeStatement.{i,x,y,r,u}) :
    AnisotropicChartBoundsStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t I W N hgood hrank hnorm hreal hm hmin v hv
  obtain ⟨𝔅, hV, hU⟩ := bruhatTitsCompletionCertificate.{u}
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, hp, -, hsplit⟩ :=
    hS 𝔅 hV hU hgood hrank hnorm hreal hv
  obtain ⟨ρ, hρ⟩ := galoisBuildingAction 𝔅 hV F l hval C.G C.redG
  have hPl := (hV l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)).affineRootSystem.apartmentAxioms
  obtain ⟨x', h, hfix, hlat⟩ := hsplit ρ hρ hPl
  obtain ⟨emb, hemb⟩ := tameBuildingDescent 𝔅 hV hU F l hval e he hp C.G C.redG ρ hρ
  obtain ⟨yF, hyF⟩ : (h • (𝔅.datum l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x' :
        𝔅.baseChangeBuilding F l C.G C.redG) ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hfix
  have hsub := Chart.subsingleton_reducedBuilding_of_minimalRoots hreal hm hmin
    (𝔅.buildingData F C.G C.redG)
  have hLl := kpAdjointCompatible 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) hPl
  have pres (g : rationalPoints C.G) (d : ℚ) (X : RationalLie.Space C.G)
      (hX : C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val) :
      C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (g • X)).val := by
    have hΛ := map_adjoint_lieFiltrationOnBuilding hLl (rationalExtend F l C.G g)
      (emb yF) ((e : ℝ) * (d : ℝ))
    rw [← hemb.equivariant, hsub.elim (g • yF) yF] at hΛ
    rw [hlat, ← mem_map_genericAdjoint, ← lieFiltrationOnBuilding_smul_apartmentMap hLl,
      ← hyF] at hX ⊢
    rw [genericEquiv_symm_smul,
      Langlands.Endoscopy.Weighted.SeparableStabilizer.extend_adjoint, ← hΛ]
    exact Submodule.mem_map_of_mem hX
  intro g
  apply (Chart.preservesSplitBounds_iff_rational hreal hv g).mpr
  intro d X
  refine ⟨fun hX => ?_, pres g d X⟩
  simpa only [inv_smul_smul] using pres g⁻¹ d (g • X) hX

end Langlands.Endoscopy.Weighted.Facet
