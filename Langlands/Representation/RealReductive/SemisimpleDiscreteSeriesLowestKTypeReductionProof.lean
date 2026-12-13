import Langlands.Representation.RealReductive.TensorHarishChandraCenter
import Langlands.Representation.RealReductive.BlattnerModelIdentification
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionStatement
import Langlands.Representation.RealReductive.FullSliceRegularSeed
import Langlands.Representation.RealReductive.GKCompositionFactorSum

/-! # Lowest compact type of discrete series from the Blattner model -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
open private map_envelopingAction_of_intertwines from
  Langlands.Representation.RealReductive.TensorHarishChandraCenter
open private compactHighestWeightSpace_eq from
  Langlands.Representation.RealReductive.FullSliceRegularSeed

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam : 𝔱 →ₗ[ℝ] ℂ}

/-- On a connected group, the model and trace hypotheses give an equivalent
Blattner model for any Harish-Chandra actions on the smooth compact-finite vectors. -/
theorem exists_equivalent_blattnerModel_ofParameter
    (hbuild : IntegralBlattnerConstructionStatement.{u,v,w})
    (hc : CompactCartanIntegralCoverStatement R) (hd : BlattnerModelDescentStatement.{u,v,w} R)
    (hcrit : StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R) (horbit : CompactCartanFormulaOrbitStatement R)
    (horth : DiscreteEllipticOrthogonalityStatement.{u,v,w} R)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hchar : DiscreteSeriesRegularCharacterStatement.{u,v,w} R) (hG : ConnectedSpace G)
    {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    (h : IsHarishChandraModuleOf R π.toFrechet ρ d) :
    ∃ X : GKModule.{u,v,w} R, R.IsBlattnerModel 𝔱 lam X ∧
      X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ d h) := by
  have ⟨ht, hl, hr, hμ, _⟩ := hπ
  obtain ⟨X, hx⟩ := exists_blattnerModel_of_cover hbuild hc hd hG ht hl hr
  obtain ⟨σ, hσ, he⟩ := hx.exists_ofParameter hcrit htrace hchar hG ht hl hr hμ
  have hrefl : R.IsWeylConjugate 𝔱 lam lam := by
    refine ⟨1, Subgroup.one_mem _, fun x hx => by simpa using hx, ?_⟩
    ext Y
    simp [RealReductiveGroup.weylAct_apply]
  obtain ⟨e, heq⟩ := isEquivalent_of_weylConjugate_ofParameter horbit horth hG hσ hπ hrefl
  have htrans := isEquivalent_harishChandraModule (π := σ.toFrechet) (τ := π.toFrechet) e heq
    (isHarishChandraModuleOf_harishChandra R σ.toFrechet) h
  exact ⟨X, hx, he.trans htrans⟩

open scoped Langlands.RealReductive in
set_option backward.isDefEq.respectTransparency false in
/-- The equivalent model controls both the infinitesimal character and the bottom
compact type needed for translation from a regular parameter. -/
theorem isFullSliceRegularSeed_of_equivalent_blattnerModel
    (hbottom : BlattnerBottomWeightStatement.{u,v,w} R)
    {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hp : R.positiveRootsOfForm 𝔱 lam = Δ) (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    {X : GKModule.{u,v,w} R} (hx : R.IsBlattnerModel 𝔱 lam X)
    (he : X.IsEquivalent (GKModule.ofRepresentation π.toFrechet _ _
      (isHarishChandraModuleOf_harishChandra R π.toFrechet))) :
    R.IsFullSliceRegularSeed ht hΔ lam μ π := by
  subst Δ
  have hs := he.hasBlattnerSpectrum ht hx.2.2.2.2.1
  refine ⟨hπ, ?_, ?_⟩
  · obtain ⟨e, _, heL⟩ := he
    obtain ⟨χ, hχ, hz⟩ := hx.2.2.2.2.2
    have heq := (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
      ht hΔ lam χ).mp hχ
    intro z
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hz' := DFunLike.congr_fun (hz z) x
    change UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = χ z • x at hz'
    have he' := map_envelopingAction_of_intertwines X.lieAction
      (harishChandraLieAction R π.toFrechet) e.toLinearMap heL z.val x
    rw [hz'] at he'
    exact he'.symm.trans ((map_smul e.toLinearMap (χ z) x).trans
      (congrArg (fun c : ℂ => c • e x) (congrFun heq z)))
  · have hb := hbottom 𝔱 ht lam hπ.2.1 hπ.2.2.1 _ _ hs
    have hw : R.compactCartanLowestKTypeWeight (R.positiveRootsOfForm 𝔱 lam) lam =
        lam + RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam) -
          (2 : ℝ) • RealReductiveGroup.rho (R.compactPositiveRoots (R.positiveRootsOfForm 𝔱 lam)) := by
      rw [RealReductiveGroup.compactCartanLowestKTypeWeight, two_smul, two_smul]
    rw [hw]
    exact hb

/-- The semisimple lowest compact type reduction. -/
theorem semisimpleDiscreteSeriesLowestKTypeReduction (R : RealReductiveGroup A G) :
    SemisimpleDiscreteSeriesLowestKTypeReductionStatement.{u,v,w} R := by
  intro hbuild hc hd hcrit hbottom htrace horbit horth hchar hG _ _ _ _ μ 𝔱 lam π hπ ρ d h
  obtain ⟨X, hx, he⟩ := exists_equivalent_blattnerModel_ofParameter hbuild hc hd hcrit htrace
    horbit horth hchar hG hπ h
  have hs := he.hasBlattnerSpectrum hπ.1 hx.2.2.2.2.1
  have hb := hbottom 𝔱 hπ.1 lam hπ.2.1 hπ.2.2.1 _ d hs
  refine ⟨?_, fun ν hn => hb.2 ν ?_⟩
  · rw [compactHighestWeightSpace_eq]
    exact hb.1
  · rw [compactHighestWeightSpace_eq] at hn
    exact hn

end Langlands.RealReductive
