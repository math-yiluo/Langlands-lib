import Langlands.Endoscopy.Weighted.FacetToralDescentKP
import Langlands.Endoscopy.Weighted.FacetTameOrbitTranslateProof
import Langlands.Endoscopy.Weighted.FacetTamePointField
import Langlands.Endoscopy.Weighted.FacetChevalleyDescentProof
import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetKPLieGaloisTransportProof

/-! # A Galois-fixed building point for a translated Lie filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open ParahoricBuildingData.LieFiltrationData ToralDescent
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] rootsFinite
open private mem_map_adjoint_iff from Langlands.Endoscopy.Weighted.FacetKPTame

namespace Orbit

variable {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {W : Words U} {t : Transport R k} {N : ℕ}

/-- The split lattice calculation at a rational apartment point precedes any
Galois fixedness condition on the filtration. -/
private theorem split_lattices (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hn : C.NormalizedBy W) (ht : C.Realizes t)
    (v : ToralPoint D ℚ) (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid)
    (hU : 𝔅.SatisfiesUnramifiedDescent)
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    (e : ℕ) (j : l →ₐ[F] SeparableClosure F)
    (hv : IsValuationExtension F l) (he : IsRamificationIndex F l e) (hrat : C.RationalOver j)
    (hPl : (𝔅.datum l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG)).base.SatisfiesApartmentAxioms) :
    ∃ (x' : (𝔅.datum l (baseChanged F l C.G)
          (isConnectedReductive_baseChanged F l C.G C.redG)).base.Apartment)
      (h : rationalPoints (baseChanged F l C.G)),
      ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
        C.splitBound v d (lieAlongEmbedding C.G j Y) ↔
          GenericLie.adjoint 𝒪[l] h⁻¹ Y ∈
            (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).lieFiltrationReal x'
              ((e : ℝ) * (d : ℝ)) := by
  obtain ⟨c, hc⟩ := facetChevalleyDescent hp hr hn l j hv hrat (hrat.torus hp hr ht)
  obtain ⟨x', h, hlat⟩ := kpSplitChevalleyLattices 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) c ((e : ℚ) • v) hPl
  refine ⟨x', h, fun d Y => ?_⟩
  obtain ⟨X, z, hz⟩ := hrat.exists_coordinates Y
  have hy : c.expand X z = Y := lieAlongEmbedding_injective C.G j ((hc X z).trans hz)
  subst Y
  have hdep (a : R) : rootDepth ((e : ℚ) • v) ((e : ℚ) * d) a = (e : ℚ) * rootDepth v d a := by
    simp [rootDepth, mul_sub]
  rw [hc, C.splitBound_expand_embedding_iff j hv he]
  simpa only [hdep, Rat.cast_mul, Rat.cast_natCast] using hlat ((e : ℚ) * d) X z

private theorem along_adjoint {l : Type u} [Field l] [ValuativeRel l] [Algebra F l]
    (C : Chart R P) (j : l →ₐ[F] SeparableClosure F)
    (b : rationalPoints (baseChanged F l C.G)) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)) :
    lieAlongEmbedding C.G j (GenericLie.adjoint 𝒪[l] b Y) =
      adjoint C.G (SeparableClosure F) (Lie.affineMap C.G j (Lie.affineBaseChangeEquiv F l C.G l
        (AffineWeil.sectionsCoeffEquiv l (baseChanged F l C.G) b))) (lieAlongEmbedding C.G j Y) := by
  change lieKernelMapLinear C.G j (Lie.kernelBaseChangeLinearEquiv F l C.G l
    (adjoint (baseChanged F l C.G) l (AffineWeil.sectionsCoeffEquiv l (baseChanged F l C.G) b) Y)) = _
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, adjoint_naturality]
  rfl

end Orbit

/-- Realize the translated filtration over a finite tame field and recover
fixedness of the point from Galois transport of its full Lie lattices. -/
theorem facetTameOrbitLattice : FacetTameOrbitLatticeStatement.{i,x,y,r,u} := by
  intro D R U k _ _ N hp hr F _ _ _ _ A B P C W t hn ht v _ a L hgal hpres 𝔅 hV hU
  obtain ⟨g, w, hg, hw⟩ := facetTameOrbitTranslate hp hr hn ht v a hpres
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hv, he, htame, hrat, b, hb⟩ :=
    C.exists_tamePointField ht g hg
  refine ⟨l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, e, j, hv, he, htame, hrat, fun ρ hρ => ?_⟩
  let hG := isConnectedReductive_baseChanged F l C.G C.redG
  let hPl := (hV l (baseChanged F l C.G) hG).affineRootSystem.apartmentAxioms
  let hLl := kpAdjointCompatible 𝔅 hV hU l (baseChanged F l C.G) hG hPl
  obtain ⟨x', h, hlat⟩ := Orbit.split_lattices hp hr hn ht w 𝔅 hV hU l e j hv he hrat hPl
  let y : 𝔅.baseChangeBuilding F l C.G C.redG :=
    (b⁻¹ * h) • (𝔅.datum l (baseChanged F l C.G) hG).base.apartmentMap x'
  have hy : ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
      L d (lieAlongEmbedding C.G j Y) ↔
        Y ∈ (kpLieFiltration (𝔅.datum l (baseChanged F l C.G) hG) hPl).lieFiltrationOnBuilding
          hLl y ((e : ℝ) * (d : ℝ)) := by
    intro d Y
    refine (hw d _).trans ?_
    rw [← hb, ← Orbit.along_adjoint C j b Y, hlat]
    unfold y
    rw [lieFiltrationOnBuilding_smul_apartmentMap, mem_map_adjoint_iff, mul_inv_rev, inv_inv,
      GenericLie.adjoint_mul]
  refine ⟨y, fun σ => ?_, fun Z hZ => (hy 0 Z).mpr ?_⟩
  · apply kpLatticePoint 𝔅 hV hU l (baseChanged F l C.G) hG hPl hLl
    intro q
    obtain ⟨τ, hτ⟩ := exists_separableClosure_lift j σ
    refine Submodule.ext fun Y => ?_
    obtain ⟨Z, rfl⟩ := (Lie.baseChangeGaloisEquiv F l C.G σ).surjective Y
    have he0 : (e : ℝ) ≠ 0 := by
      have h : e ≠ 0 := fun h => htame (h.symm ▸ dvd_zero _)
      exact_mod_cast h
    have hq : ((q : ℚ) : ℝ) = (e : ℝ) * (((q / e : ℚ)) : ℝ) := by
      push_cast
      field_simp
    have hconj : lieAlongEmbedding C.G j (Lie.baseChangeGaloisEquiv F l C.G σ Z) =
        τ • lieAlongEmbedding C.G j Z :=
      lieAlongEmbedding_baseChangeGaloisEquiv C.G j σ τ hτ Z
    rw [← kpLieGaloisTransport 𝔅 hV hU F l hv C.G C.redG ρ hρ hPl hLl σ _ (q : ℝ) Z,
      hq, ← hy, ← hy, hconj]
    exact (hgal τ _ _).symm
  · rw [Rat.cast_zero, mul_zero]
    exact hZ

end Langlands.Endoscopy.Weighted.Facet
