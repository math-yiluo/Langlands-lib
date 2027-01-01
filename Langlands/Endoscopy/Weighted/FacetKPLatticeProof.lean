import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetKPTameSplitProof
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetTameSplitPointProof
import Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof

/-! # Lie lattices of a normalized chart by descent from its field of rationality -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Over the given field of rationality of the normalized chart, the torus of
its Chevalley pinning is a split maximal algebraic torus of the base change. -/
theorem Chart.RationalOver.hasSplitMaximalTorus
    {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {N : ℕ}
    {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    {j : l →ₐ[F] SeparableClosure F} (hrat : C.RationalOver j)
    (hgood : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (hnorm : C.NormalizedBy w) (hreal : C.Realizes t) (hval : IsValuationExtension F l) :
    HasSplitMaximalTorus (baseChanged F l C.G) := by
  obtain ⟨c, -⟩ := facetChevalleyDescent hgood hrank hnorm l j hval hrat
    (hrat.torus hgood hrank hreal)
  exact ⟨c.p.torus, c.p.inclusion, c.p.isSplitTorus, c.p.isMaximalTorus⟩

open private mem_map_adjoint_iff from Langlands.Endoscopy.Weighted.FacetKPTame

/-- A single tame field realizes both the split maximal torus for Lie descent
and the fixed point at which the split bounds describe the upper lattices. -/
theorem facetKPLattice : FacetKPLatticeStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal hpos hP
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, hp, hrat⟩ := facetTameSplitField hreal
  have hsplit := hrat.hasSplitMaximalTorus hgood hrank hnorm hreal hval
  obtain ⟨ρ, hρ⟩ := galoisBuildingAction 𝔅 hV F l hval C.G C.redG
  have hPl := (hV l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)).affineRootSystem.apartmentAxioms
  obtain ⟨x', h, hfix, hlat⟩ := facetTameSplitPoint 𝔅 hV hU hgood hrank hnorm hreal hpos
    l e j hval he hp hrat ρ hρ hPl
  obtain ⟨emb, hemb⟩ := tameBuildingDescent 𝔅 hV hU F l hval e he hp C.G C.redG ρ hρ
  obtain ⟨yF, hyF⟩ : (h • (𝔅.datum l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x' :
        𝔅.baseChangeBuilding F l C.G C.redG) ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hfix
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F C.G C.redG).exists_smul_apartmentMap yF
  have hL := kpAdjointCompatible 𝔅 hV hU F C.G C.redG hP
  have hLl := kpAdjointCompatible 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) hPl
  refine ⟨x, g, fun d X => (hlat d X).trans ?_⟩
  have hdesc := kpLieTameDescentSplit 𝔅 hV hU F l hval e he hp C.G C.redG hsplit
    ρ hρ emb hemb hP hL hPl hLl
    (g • (𝔅.buildingData F C.G C.redG).apartmentMap x) (d : ℝ)
    ((GenericLie.equiv 𝒪[F] C.G).symm X)
  rw [← mem_map_adjoint_iff, ← lieFiltrationOnBuilding_smul_apartmentMap hLl, ← hyF, ← hdesc,
    lieFiltrationOnBuilding_smul_apartmentMap hL, mem_map_adjoint_iff]

end Langlands.Endoscopy.Weighted.Facet
