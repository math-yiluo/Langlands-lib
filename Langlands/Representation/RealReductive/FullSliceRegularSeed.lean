import Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.ReductiveRealizationInfinitesimalCharacter

noncomputable section

open Function Langlands.Algebra.LieEnvelopingEquiv Langlands.Archimedean MeasureTheory Set
open scoped Langlands.RealReductive TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private compactHighestWeightSpace from
  Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}

private theorem compactHighestWeightSpace_eq
    {V : Type w} [AddCommGroup V] [Module ℂ V] (P : Set (𝔱 →ₗ[ℝ] ℂ))
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    compactHighestWeightSpace R 𝔱 P d ν = R.compactCartanHighestWeightSpace P d ν := by
  ext x
  rw [R.mem_compactCartanHighestWeightSpace, R.mem_compactCartanWeightSpace]
  simp only [compactHighestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, Subtype.forall]

section Measure

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}

set_option backward.isDefEq.respectTransparency false in
/-- The scalar infinitesimal character and lowest compact type of a regular discrete
series transport from the norm-one group when it is the full group. -/
theorem fullSliceRegularSeed_scalar_and_lowestKType [ConnectedSpace G]
    (hParam : DiscreteSeriesParametrizationStatement.{u, v, w} R)
    (hLowest : DiscreteSeriesLowestKTypeStatement.{u, v, w} R)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hpos : R.positiveRootsOfForm 𝔱 lam = Δ)
    {π : HilbertRepresentation.{v, w} G} (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) ∧
    R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ lam) (harishChandraLieAction R π.toFrechet) := by
  let hI := R.isInnerType_of_connectedSpace
  let S := R.zeroReductive hI
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  let e := (R.fullSliceEquiv h₀).symm
  let : ConnectedSpace R.zeroGroup := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  have he (g : G) : S.toUnits (e g) = R.toUnits g := rfl
  have hD : R.dagger = S.dagger := rfl
  let 𝔱' := R.subalgebraOfToUnitsEquiv S e he 𝔱
  let b := R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
  let p := b.toLinearEquiv.toLinearMap
  let F := R.cartanFormEquivOfToUnitsEquiv S e he 𝔱
  let j := R.complexLieAlgEquivOfToUnitsEquiv S e he
  let Δ' := F '' Δ
  let π' := π.comapEquiv e.symm
  let μ' := μ.map (R.zeroGroupEquivOfToUnitsEquiv S e)
  have hπ' : S.IsDiscreteSeriesOfParameter 𝔱' (F lam) μ' π' :=
    R.isDiscreteSeriesOfParameter_toUnitsEquiv S e he π hD hπ
  have h𝔱' := hπ'.1
  have hμ' := hπ'.2.2.2.1
  have hΔ' : S.IsPositiveSystem 𝔱' Δ' := R.isPositiveSystem_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hΔ
  have hpos' : S.positiveRootsOfForm 𝔱' (F lam) = Δ' := by
    rw [R.positiveRootsOfForm_cartanFormEquivOfToUnitsEquiv S e he 𝔱 h𝔱.1, hpos]
  obtain ⟨ρ', d', ξ', hHC', hξ', hscalar'⟩ :=
    ((hParam hI inferInstance) μ' hμ' 𝔱' h𝔱').2.2.2.1 (F lam) π' hπ'
  let d := harishChandraLieAction R π.toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let E := R.harishChandraSpaceEquivOfToUnitsEquiv S e he π' hD
  have hLie (Y : R.complexLieAlgebra) (x : harishChandraSpace R π.toFrechet) :
      E (d Y x) = d' (j Y) (E x) :=
    R.harishChandraSpaceEquivOfToUnitsEquiv_lie S e he π' hD hHC hHC' Y x
  refine ⟨?_, ?_⟩
  · let ζ := R.compactCartanCentralCharacter h𝔱 hΔ lam
    have hζ := R.isInfinitesimalCharacterOfParameter_toUnitsEquiv S e he 𝔱 hD h𝔱
      (R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam)
    rw [hpos'] at hξ'
    have hξeq : (ξ' : S.envelopingCenter → ℂ) = transportCentralCharacter j ζ :=
      ((S.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter h𝔱' hΔ'
        (F lam) ξ').mp hξ').trans
      (((S.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter h𝔱' hΔ'
        (F lam) (transportCentralCharacter j ζ)).mp hζ).symm)
    intro z
    apply LinearMap.ext
    intro x
    apply E.injective
    let z' := center (enveloping j) z
    have hact := lift_enveloping_apply_of_intertwines j E hLie z.val x
    have hz' := DFunLike.congr_fun (hscalar' z') (E x)
    change (UniversalEnvelopingAlgebra.lift ℂ d') (enveloping j z.val) (E x) =
      ξ' z' • E x at hz'
    change E ((UniversalEnvelopingAlgebra.lift ℂ d) z.val x) = E (ζ z • x)
    refine hact.trans (hz'.trans ?_)
    rw [congrFun hξeq z', transportCentralCharacter_apply_center, map_smul]
  · let P := R.compactPositiveRoots Δ
    let P' := S.compactPositiveRoots Δ'
    let low' := F lam + rho Δ' - (2 : ℝ) • rho P'
    have hP : P' = F '' P := by
      ext α'
      constructor
      · rintro ⟨⟨α, hα, rfl⟩, hcompact⟩
        exact ⟨α, ⟨hα, (R.isCompactRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱 hD α).mp
          hcompact⟩, rfl⟩
      · rintro ⟨α, ⟨hα, hcompact⟩, rfl⟩
        exact ⟨⟨α, hα, rfl⟩,
          (R.isCompactRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱 hD α).mpr hcompact⟩
    have hPull (α : 𝔱 →ₗ[ℝ] ℂ) : (F α).comp p = α :=
      LinearMap.ext (R.cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv S e he 𝔱 α)
    have hPullImage (Ω : Set (𝔱 →ₗ[ℝ] ℂ)) : (·.comp p) '' (F '' Ω) = Ω := by
      rw [Set.image_image]
      change (fun α => (F α).comp p) '' Ω = Ω
      rw [show (fun α => (F α).comp p) = id from funext hPull, Set.image_id]
    have hLow : low'.comp p + 0 = R.compactCartanLowestKTypeWeight Δ lam := by
      dsimp only [low', Δ']
      rw [hP, R.rho_cartanFormEquivOfToUnitsEquiv S e he 𝔱,
        R.rho_cartanFormEquivOfToUnitsEquiv S e he 𝔱]
      ext X
      have hPullApply (α : 𝔱 →ₗ[ℝ] ℂ) : F α (p X) = α X :=
        DFunLike.congr_fun (hPull α) X
      change ((F lam + F (rho Δ) - (2 : ℝ) • F (rho P)).comp p + 0) X =
        (lam + rho Δ - 2 • rho P) X
      simp only [add_zero, two_smul, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.add_apply, hPullApply]
    have hCartan (X : 𝔱) (y : harishChandraSpace S π'.toFrechet) :
        d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (E.symm y) =
          E.symm (d' ((1 : ℂ) ⊗ₜ[ℝ] (p X : S.lieAlgebra)) y) + (0 : ℂ) • E.symm y := by
      rw [zero_smul, add_zero]
      apply E.injective
      rw [hLie, R.complexLieAlgEquivOfToUnitsEquiv_tmul S e he,
        E.apply_symm_apply, E.apply_symm_apply]
      rfl
    have hIntertwines (Y : S.complexLieAlgebra) (y : harishChandraSpace S π'.toFrechet) :
        d (j.symm Y) (E.symm y) = E.symm (d' Y y) := by
      apply E.injective
      rw [hLie, j.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]
    have hRoots (α : 𝔱' →ₗ[ℝ] ℂ) (_ : α ∈ P') :
        (S.rootSpace 𝔱' α).map j.symm.toLinearEquiv.toLinearMap = R.rootSpace 𝔱 (α.comp p) := by
      obtain ⟨β, rfl⟩ := F.surjective α
      rw [hPull, ← R.map_rootSpace_complexLieAlgEquivOfToUnitsEquiv S e he 𝔱 β,
        ← Submodule.map_comp]
      have hId : j.symm.toLinearEquiv.toLinearMap.comp j.toLinearEquiv.toLinearMap =
          LinearMap.id := LinearMap.ext j.symm_apply_apply
      rw [hId, Submodule.map_id]
    have hK := hLowest hI (inferInstance : ConnectedSpace R.zeroGroup) μ' hμ' 𝔱'
      (F lam) π' hπ' ρ' d' hHC'
    have hK' : Module.finrank ℂ (compactHighestWeightSpace S 𝔱' P' d' low') = 1 ∧
        ∀ ν : 𝔱' →ₗ[ℝ] ℂ, compactHighestWeightSpace S 𝔱' P' d' ν ≠ ⊥ →
          ∃ roots : List (𝔱' →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ') ∧ ν = low' + roots.sum := by
      rw [hpos'] at hK
      exact hK
    have h := compactHighestWeights_transport (Δₖ := P') E.symm j.symm.toLinearEquiv.toLinearMap
      p 0 hCartan hIntertwines hRoots b.symm.toLinearEquiv.toLinearMap b.apply_symm_apply Δ' low'
      hK'.1 hK'.2
    rw [hP, hPullImage P, hPullImage Δ, hLow] at h
    refine ⟨(LinearEquiv.ofEq _ _ (R.compactHighestWeightSpace_eq P d
      (R.compactCartanLowestKTypeWeight Δ lam))).finrank_eq.symm.trans h.1, ?_⟩
    intro ν hν
    apply h.2 ν
    rwa [R.compactHighestWeightSpace_eq]

end Measure

variable {μ : Measure R.zeroGroup}

/-- A discrete-series seed with the centre action and lowest compact type
needed for translation from the regular block. -/
def IsFullSliceRegularSeed (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (μ : Measure R.zeroGroup) (π : HilbertRepresentation.{v, w} G) : Prop :=
  R.IsDiscreteSeriesOfParameter 𝔱 lam μ π ∧
  HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
    (R.compactCartanCentralCharacter h𝔱 hΔ lam) ∧
  R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
    (R.compactCartanLowestKTypeWeight Δ lam) (harishChandraLieAction R π.toFrechet)

/-- The regular parameter obtained by adding `2ρ` has a discrete-series seed
with its specified scalar centre action and lowest compact type. -/
theorem exists_fullSliceRegularSeed_of_two_rho [ConnectedSpace G] [μ.IsHaarMeasure]
    (hParam : DiscreteSeriesParametrizationStatement.{u, v, w} R)
    (hLowest : DiscreteSeriesLowestKTypeStatement.{u, v, w} R)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    ∃ π : HilbertRepresentation.{v, w} G, R.IsFullSliceRegularSeed h𝔱 hΔ (lam + 2 • rho Δ) μ π := by
  obtain ⟨hparam, hreg, hpos⟩ := R.regularHarishChandraParameter_add_two_rho h𝔱 hΔ hdom hint
  obtain ⟨π, hπ⟩ := R.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    R.isInnerType_of_connectedSpace hParam inferInstance (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
    μ inferInstance 𝔱 _ h𝔱 hparam hreg
  exact ⟨π, hπ, R.fullSliceRegularSeed_scalar_and_lowestKType hParam hLowest h𝔱 hΔ hpos hπ⟩

end Langlands.RealReductive.RealReductiveGroup
