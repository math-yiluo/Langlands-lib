import Langlands.Representation.RealReductive.CompactCartanLowestWeightInvolution
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters
import Langlands.Representation.RealReductive.SingularTranslationFromPrimaryRoundTrips

/-! # Irreducibility of a given limit from the regular seed and primary round trips -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The linear equivalence from an injective realization of a tensoring image
onto the corresponding translated module. -/
def GKModule.tensoringImageEquiv (D X E : GKModule.{u, v, w} R)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)
    (i : D.Space →ₗ[ℂ] X.Space ⊗[ℂ] E.Space) (hi : Function.Injective i)
    (hr : LinearMap.range i = generalizedEigenspace (tensorLieAction X.lieAction E.lieAction) χ) :
    D.Space ≃ₗ[ℂ] (X.translation E χ hR).Space := by
  let T := X.translation E χ hR
  let j : D.Space →ₗ[ℂ] T.Space := i.codRestrict _ (fun x => hr ▸ LinearMap.mem_range_self i x)
  have hj : Function.Injective j := fun _ _ h => hi (congrArg Subtype.val h)
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y.val ∈ LinearMap.range i := hr.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact LinearEquiv.ofBijective j ⟨hj, hsurj⟩

/-- An image in the sense of the tensoring functor inherits irreducibility
from the generalized central block. -/
theorem GKModule.isIrreducible_of_isTensoringImage (D X E : GKModule.{u, v, w} R)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)
    (himage : IsTensoringImage D.compactAction D.lieAction X.compactAction X.lieAction
      E.compactAction E.lieAction χ) (hirr : (X.translation E χ hR).IsIrreducible) :
    D.IsIrreducible := by
  obtain ⟨i, hi, hK, hL, hr⟩ := himage
  let T := X.translation E χ hR
  let e := D.tensoringImageEquiv X E χ hR i hi hr
  let j := e.toLinearMap
  have hj : Function.Injective j := e.injective
  have hsurj : Function.Surjective j := e.surjective
  have hT : Nontrivial T.Space := hirr.1
  refine ⟨hsurj.nontrivial, fun S hSK hSL => ?_⟩
  have hm : S.map j = ⊥ ∨ S.map j = ⊤ := by
    refine hirr.2 (S.map j) ?_ ?_
    · rintro k _ ⟨x, hx, rfl⟩
      exact ⟨_, hSK k x hx, Subtype.ext (hK k x)⟩
    · rintro Y _ ⟨x, hx, rfl⟩
      exact ⟨_, hSL Y x hx, Subtype.ext (hL Y x)⟩
  rcases hm with hm | hm
  · left
    exact (Submodule.map_injective_of_injective hj) (hm.trans (Submodule.map_bot j).symm)
  · right
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := (show j x ∈ S.map j by rw [hm]; trivial)
    exact hj he ▸ hy

/-- The compact action is determined by the restriction of the group action. -/
theorem IsHarishChandraModuleOf.compactAction_eq {π : FrechetRepresentation.{v, w} G}
    {ρ ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {d d' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ d) (h' : IsHarishChandraModuleOf R π ρ' d') :
    ρ = ρ' := by
  ext k x : 2
  exact Subtype.ext ((h.1 k x).trans (h'.1 k x).symm)

namespace RealReductiveGroup

variable (R) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {lam mu : 𝔱 →ₗ[ℝ] ℂ}

/-- A regular integral parameter above the wall determines the integral
shift condition in the specified chamber, also on the wall. -/
theorem isAnalyticallyIntegral_sub_rho_of_regular_shift
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hlam : R.IsDominant 𝔱 Δ lam) (hmu : R.IsDominant 𝔱 Δ mu)
    (hint : R.IsAnalyticallyIntegral 𝔱 mu) (hreg : R.IsRegularParameter 𝔱 (lam + mu))
    (hpar : R.IsHarishChandraParameter 𝔱 (lam + mu)) :
    R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ) := by
  have h := isAnalyticallyIntegral_sub_rho_positiveRootsOfForm h𝔱 (compactCartanCharacterData R)
    (compactCartanRootNegation R) hreg hpar
  rw [R.positiveRootsOfForm_add_eq_of_dominant 𝔱 h𝔱 hΔ hlam hmu hreg] at h
  rw [show lam - rho Δ = lam + mu - rho Δ - mu by abel]
  exact (R.analyticallyIntegralForms 𝔱).sub_mem h hint

variable [ConnectedSpace G]

local notation "HC" => GKModule.ofHilbertRepresentation R

set_option maxHeartbeats 1000000 in
/-- A nondegenerate limit is irreducible given the central character and lowest
compact type of the regular seeds and primary round trips for these translations. -/
theorem isIrreducible_limit_of_regularSeed_primaryRoundTrips
    {δ : HilbertRepresentation.{v, w} G}
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (hseed : ∀ (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
      (ζ : 𝔱 →ₗ[ℝ] ℂ) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (m : Measure R.zeroGroup) (π : HilbertRepresentation.{v, w} G),
      R.IsDiscreteSeriesOfParameter 𝔱 ζ m π → R.positiveRootsOfForm 𝔱 ζ = Δ →
      HasSpecifiedInfinitesimalCharacter R ((HC) π).lieAction
        (R.compactCartanCentralCharacter h𝔱 hΔ ζ) ∧
      R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
        (R.compactCartanLowestKTypeWeight Δ ζ) ((HC) π).lieAction)
    (hround : ∀ (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
      (μ : 𝔱 →ₗ[ℝ] ℂ) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (m : Measure R.zeroGroup) (π F : HilbertRepresentation.{v, w} G)
      [FiniteDimensional ℂ F.toFrechet.Space],
      R.IsDominant 𝔱 Δ lam → R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ) →
      R.IsDominant 𝔱 Δ μ → R.IsAnalyticallyIntegral 𝔱 μ →
      R.IsDiscreteSeriesOfParameter 𝔱 (lam + μ) m π →
      HasSpecifiedInfinitesimalCharacter R ((HC) π).lieAction
        (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) →
      F.IsIrreducible → ∀ f : ((HC) F).Space, f ≠ 0 →
      f ∈ R.compactCartanWeightSpace ((HC) F).lieAction (-μ) →
      (∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), ((HC) F).lieAction Y f = 0) →
      let χ := R.compactCartanCentralCharacter h𝔱 hΔ lam
      let ψ := R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)
      (((HC) π).translation ((HC) F) χ R.isInnerType_of_connectedSpace).HasPrimaryRoundTrips
        ((HC) F) χ ψ R.isInnerType_of_connectedSpace) :
    ((HC) δ).IsIrreducible := by
  obtain ⟨h𝔱, -, hΔ, hdom, μ, hintμ, hdomμ, hreg, _, _, m, π, hπ, F, hfin, hF,
    χ, hχ, ρδ, dδ, ρπ, dπ, ρF, dF, hcδ, hcπ, hcF, ⟨f, hf, hw, hk⟩, hi⟩ := hlim
  let : FiniteDimensional ℂ F.toFrechet.Space := hfin
  have hcanonδ := isHarishChandraModuleOf_harishChandra R δ.toFrechet
  have hcanonπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hcanonF := isHarishChandraModuleOf_harishChandra R F.toFrechet
  rw [hcδ.compactAction_eq hcanonδ, hcδ.lieAction_eq hcanonδ,
    hcπ.compactAction_eq hcanonπ, hcπ.lieAction_eq hcanonπ,
    hcF.compactAction_eq hcanonF, hcF.lieAction_eq hcanonF,
    (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter h𝔱 hΔ lam χ).mp hχ] at hi
  rw [hcF.lieAction_eq hcanonF] at hw hk
  have hweight : f ∈ R.compactCartanWeightSpace ((HC) F).lieAction (-μ) :=
    (R.mem_compactCartanWeightSpace (V := ((HC) F).Space) (d := ((HC) F).lieAction) (η := -μ)).mpr hw
  have hint := R.isAnalyticallyIntegral_sub_rho_of_regular_shift h𝔱 hΔ hdom hdomμ hintμ hreg hπ.2.1
  obtain ⟨hψ, hV⟩ := hseed h𝔱 hΔ _ m π hπ
    (R.positiveRootsOfForm_add_eq_of_dominant 𝔱 h𝔱 hΔ hdom hdomμ hreg)
  have hUnitπ : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1
    ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan h𝔱).ge trivial⟩
  have hadmFull := R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hUnitπ
  have hXirr : ((HC) π).IsIrreducible :=
    isIrreducibleGKModule_of_isHarishChandraModuleOf hadmFull hπ.2.2.2.2.1 hcanonπ
  have hadm : ((HC) π).IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmFull hcanonπ
  have hl := R.hasLowestCompactCartanHighestWeight_of_finite_translation F h𝔱 hΔ hintμ hdom hint hnd
    ((HC) π).lieAction ((HC) F).lieAction ((HC) π).compatible hadm hV hψ hF hcanonF hf hweight hk
  have hp := hround h𝔱 hΔ μ m π F hdom hint hdomμ hintμ hπ hψ hF f hf hweight hk
  let φ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  let ψ := R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)
  refine GKModule.isIrreducible_of_isTensoringImage ((HC) δ) ((HC) π) ((HC) F) φ
    R.isInnerType_of_connectedSpace hi ?_
  exact GKModule.isIrreducible_translation_of_compactHighestWeight_finrank_one ((HC) π) ((HC) F)
    R.isInnerType_of_connectedSpace φ ψ h𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam)
    hXirr hadm hψ hp hl.1

end RealReductiveGroup
end Langlands.RealReductive
