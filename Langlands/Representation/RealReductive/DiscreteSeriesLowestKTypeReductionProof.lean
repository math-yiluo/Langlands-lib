import Langlands.Representation.RealReductive.CompactCentreDerivedCharacter
import Langlands.Representation.RealReductive.CompactCentreDerivedLieAction
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeReductionStatement

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private hasLowestKType from
  Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement
open private parametrizationOnSlice from
  Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restriction to the derived group and the central shift transport both lowest
`K`-type conclusions. -/
theorem discreteSeriesLowestKTypeReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesLowestKTypeReductionStatement.{u, v, w} R := by
  intro hparam hsem hproduct hR hconn
  let S := R.zeroReductive hR
  change ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
    (μ : Measure S.zeroGroup), μ.IsHaarMeasure →
    ∀ (𝔱 : LieSubalgebra ℝ S.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
      (π : HilbertRepresentation.{v, w} R.zeroGroup), S.IsDiscreteSeriesOfParameter 𝔱 lam μ π →
        hasLowestKType S 𝔱 lam π
  intro _ _ μ hμ 𝔱 lam π hπ
  let : μ.IsHaarMeasure := hμ
  have hslice : parametrizationOnSlice.{u, v, w} S := hparam hR hconn
  obtain ⟨hZ, hcentral⟩ := (hslice μ hμ 𝔱 hπ.1).2.2.2.2
  obtain ⟨ξ, hξcont, hξdiff, hξact⟩ := hcentral lam π hπ
  obtain ⟨P, hP⟩ := hproduct hR hconn (S.isCompact_center_of_le_compactCartan hπ.1 hZ)
  obtain ⟨C⟩ := hP 𝔱 hπ.1
  let χ := CompactCentreDerivedProduct.restrictCartanCharacterToCentre hZ ξ
  have hχcont : Continuous χ :=
    CompactCentreDerivedProduct.continuous_restrictCartanCharacterToCentre hZ hξcont
  have hχ (z : centreIdentityComponent R.zeroGroup) (x : π.Space) :
      π.action (z : R.zeroGroup) x = (χ z : ℂ) • x :=
    hξact ⟨z, centreIdentityComponent_le_center z.property⟩ x
  obtain ⟨_, hHC, hRegular, _, hirr, hdisc, η, Θ, hΘ, hformula⟩ := hπ
  have hη : η = 1 := by
    ext a
    obtain ⟨X, hX, hXa⟩ := S.mem_splitComponent.mp a.property
    rw [P.target_lieSplitComponent] at hX
    have ha : a = 1 := by
      apply Subtype.ext
      rw [(Submodule.mem_bot ℝ).mp hX, S.exp_zero] at hXa
      exact hXa.symm
    simp [ha]
  subst η
  let : MeasurableSpace P.derivedGroup.zeroGroup := borel _
  let : BorelSpace P.derivedGroup.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace (centreIdentityComponent R.zeroGroup) := borel _
  let : BorelSpace (centreIdentityComponent R.zeroGroup) := ⟨rfl⟩
  obtain ⟨ν, τ, hν, hτ, hprob, hpush⟩ := P.haar_product μ hμ
  let : ν.IsHaarMeasure := hν
  let : τ.IsHaarMeasure := hτ
  let : IsProbabilityMeasure τ := hprob
  have hμprod : (ν.prod τ).map P.zeroGroupMultiplication = μ := hpush
  let πD := π.restrict (commutator R.zeroGroup)
  let lamD := lam.comp C.inclusion
  let ΘD := P.derivedCharacterAverage τ χ Θ
  have hπD : P.derivedGroup.IsDiscreteSeriesOfParameter C.cartan lamD ν πD := by
    refine ⟨C.cartan_compact, C.isHarishChandraParameter_comp lam hHC,
      C.isRegularParameter_comp lam hRegular, hν, P.isIrreducible_restrict hχ hirr,
      P.isDiscreteSeries_restrict hμprod hχ hdisc hirr, 1, ΘD,
      P.isRegularCharacterFunction_restrict hμprod hΘ hχcont hχ, ?_⟩
    exact C.isDiscreteSeriesCharacterFormula_of_restriction lam hformula
      (fun d hd => P.derivedCharacterAverage_eq_of_isRegular hΘ hχ d hd)
  let dσ := harishChandraLieAction P.derivedGroup πD.toFrechet
  have hD := isHarishChandraModuleOf_harishChandra P.derivedGroup πD.toFrechet
  obtain ⟨hLow, hBound⟩ := hsem P.derivedGroup P.derived_connected P.derived_semisimple
    P.derived_finite_center ν C.cartan lamD πD hπD _ dσ hD
  intro ρ dπ hG
  let Δ := P.derivedGroup.positiveRootsOfForm C.cartan lamD
  let Δₖ := {α ∈ Δ | P.derivedGroup.IsCompactRoot C.cartan α}
  let low := lamD + RealReductiveGroup.rho Δ - (2 : ℝ) • RealReductiveGroup.rho Δₖ
  have hRoots (α : C.cartan →ₗ[ℝ] ℂ) (hα : α ∈ Δₖ) :
      (P.derivedGroup.rootSpace C.cartan α).map P.complexInclusion.toLinearMap =
        S.rootSpace 𝔱 (α.comp C.projection) :=
    C.root_space_image α hα.1.1.1
  have hΔ : (·.comp C.projection) '' Δ = S.positiveRootsOfForm 𝔱 lam :=
    (C.positiveRootsOfForm_eq_image lam).symm
  have hΔₖ : (·.comp C.projection) '' Δₖ =
      {α ∈ S.positiveRootsOfForm 𝔱 lam | S.IsCompactRoot 𝔱 α} :=
    (C.compactPositiveRootsOfForm_eq_image lam).symm
  have hlow : low.comp C.projection + C.centralCartanForm lam =
      lam + RealReductiveGroup.rho (S.positiveRootsOfForm 𝔱 lam) -
        (2 : ℝ) • RealReductiveGroup.rho {α ∈ S.positiveRootsOfForm 𝔱 lam | S.IsCompactRoot 𝔱 α} := by
    rw [← hΔₖ, ← hΔ]
    simp only [rho_image_comp_of_surjective C.projection C.projection_leftInverse.surjective,
      low, lamD, CompactCentreDerivedProduct.CartanData.centralCartanForm,
      LinearMap.sub_comp, LinearMap.add_comp, LinearMap.smul_comp]
    abel
  have htransport := compactHighestWeights_transport
    (P.harishChandraSpaceEquiv hχ hdisc.1 hirr) P.complexInclusion.toLinearMap
    C.projection (C.centralCartanForm lam)
    (C.harishChandraSpaceEquiv_cartan lam hZ hξdiff hχ hdisc.1 hirr hG hD)
    (P.harishChandraSpaceEquiv_intertwines hχ hdisc.1 hirr hG hD)
    hRoots C.inclusion C.projection_leftInverse Δ low hLow hBound
  rw [hΔ, hΔₖ, hlow] at htransport
  exact htransport

end Langlands.RealReductive
