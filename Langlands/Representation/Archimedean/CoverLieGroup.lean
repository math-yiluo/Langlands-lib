import Langlands.Geometry.Manifold.LocalHomeomorphManifold
import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Langlands.Representation.RealReductive.ExponentialChartDifferential

/-! # Lie group charts on a finite central cover -/

set_option autoImplicit false

noncomputable section

open Function Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)

omit [IsTopologicalGroup E] in
/-- The atlas obtained by lifting the exponential charts of the base. -/
@[instance_reducible]
def coverChartedSpace (hp : IsFiniteCentralCover p) : ChartedSpace R.lieAlgebra E :=
  letI := R.expChartedSpace
  hp.isLocalHomeomorph.liftedChartedSpace

/-- The lifted charts make the covering group a Lie group. -/
theorem lieGroup_cover (hp : IsFiniteCentralCover p) (n : ℕ∞ω) :
    letI := R.coverChartedSpace p hp
    LieGroup 𝓘R n E := by
  let := R.expChartedSpace
  let := R.lieGroup n
  exact p.lieGroup_liftedChartedSpace hp.isLocalHomeomorph 𝓘R

omit [IsTopologicalGroup E] in
/-- The covering projection is smooth in the lifted exponential atlas. -/
theorem contMDiff_coverProjection (hp : IsFiniteCentralCover p) :
    letI := R.expChartedSpace
    letI := R.coverChartedSpace p hp
    ContMDiff 𝓘R 𝓘R ∞ (p : E → G) := by
  let := R.expChartedSpace
  exact hp.isLocalHomeomorph.contMDiff_liftedChartedSpace 𝓘R

omit [IsTopologicalGroup E] in
private theorem extChartAt_cover (hp : IsFiniteCentralCover p) (x : E) :
    letI := R.expChartedSpace
    letI := R.coverChartedSpace p hp
    (extChartAt 𝓘R x : E → R.lieAlgebra) = (extChartAt 𝓘R (p x) : G → R.lieAlgebra) ∘ p := by
  funext z
  change R.expChart (p x) ((hp.isLocalHomeomorph.localInverseAt x).symm z) = R.expChart (p x) (p z)
  rw [IsLocalHomeomorph.localInverseAt_symm]

omit [IsTopologicalGroup E] in
/-- The differential of the projection is the identity in the common model
space at the two identities. -/
theorem mfderiv_coverProjection_one (hp : IsFiniteCentralCover p) :
    letI := R.expChartedSpace
    letI := R.coverChartedSpace p hp
    mfderiv 𝓘R 𝓘R p (1 : E) = ContinuousLinearMap.id ℝ R.lieAlgebra := by
  let := R.expChartedSpace
  let := R.coverChartedSpace p hp
  let := R.isManifold 1
  let : IsManifold 𝓘R 1 E := hp.isLocalHomeomorph.isManifold_liftedChartedSpace 𝓘R
  have hc := R.extChartAt_cover p hp 1
  have hd : MDifferentiableAt 𝓘R 𝓘R p (1 : E) :=
    (R.contMDiff_coverProjection p hp).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp (1 : E)
    (mdifferentiableAt_extChartAt (I := 𝓘R) (mem_chart_source R.lieAlgebra (p 1))) hd
  rw [← hc, mfderiv_extChartAt_self, mfderiv_extChartAt_self] at h
  change ContinuousLinearMap.id ℝ R.lieAlgebra =
    (ContinuousLinearMap.id ℝ R.lieAlgebra).comp (mfderiv 𝓘R 𝓘R p (1 : E)) at h
  apply ContinuousLinearMap.ext
  intro X
  exact congrArg (fun L : R.lieAlgebra →L[ℝ] R.lieAlgebra => L X) h.symm

/-- The ambient Lie algebra identifies with the Lie algebra of the cover.
The map on the chart model space is the identity. -/
def coverLieEquiv (hp : IsFiniteCentralCover p) :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp (minSmoothness ℝ 3)
    R.lieAlgebra ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘R E := by
  let := R.expChartedSpace
  let := R.coverChartedSpace p hp
  let := R.lieGroup (minSmoothness ℝ 3)
  let := R.lieGroup ∞
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.isEmbedding.t2Space
  have hproj (X : GroupLieAlgebra 𝓘R E) : groupHomTangent 𝓘R 𝓘R p X = X :=
    congrArg (fun L : R.lieAlgebra →L[ℝ] R.lieAlgebra => L X)
      (R.mfderiv_coverProjection_one p hp)
  refine
    { toFun := fun X => X
      invFun := fun X => X
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := ?_ }
  intro X Y
  let X' : GroupLieAlgebra 𝓘R E := X
  let Y' : GroupLieAlgebra 𝓘R E := Y
  have h := groupHomTangent_lie_of_separating 𝓘R 𝓘R p
    (R.contMDiff_coverProjection p hp) (eq_zero_of_forall_mvfderiv_eq_zero 𝓘R 1) X' Y'
  let brE : GroupLieAlgebra 𝓘R E := ⁅X', Y'⁆
  have hbr : (show GroupLieAlgebra 𝓘R G from brE) =
      ⁅(show GroupLieAlgebra 𝓘R G from X'), (show GroupLieAlgebra 𝓘R G from Y')⁆ := by
    simpa only [brE, hproj] using h
  exact (R.expChartLieEquiv.map_lie X Y).trans hbr.symm

/-- A lifted exponential line has the prescribed velocity at the identity. -/
theorem hasMFDerivAt_coverExp_smul (hp : IsFiniteCentralCover p) (X : R.lieAlgebra) :
    letI := R.coverChartedSpace p hp
    HasMFDerivAt 𝓘(ℝ) 𝓘R (fun t : ℝ => R.coverExp p (t • X)) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X) := by
  let := R.expChartedSpace
  let := R.coverChartedSpace p hp
  let γ : ℝ → E := fun t => R.coverExp p (t • X)
  have h₀ : γ 0 = 1 := by simp [γ, R.coverExp_zero p hp]
  have hγ : Continuous γ := (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  refine ⟨hγ.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, show R.coverExp p ((0 : ℝ) • X) = 1 from h₀,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, Set.range_id, id_eq]
  rw [R.extChartAt_cover p hp 1, map_one, Function.comp_assoc]
  have hproj : (p : E → G) ∘ γ = fun t : ℝ => R.exp (t • X) :=
    funext fun _ => R.project_coverExp p hp _
  change HasFDerivWithinAt ((extChartAt 𝓘R (1 : G) : G → R.lieAlgebra) ∘ ((p : E → G) ∘ γ))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X) Set.univ 0
  rw [hproj]
  have h := R.hasDerivAt_expChart_one (by simp) (R.hasDerivAt_toUnits_exp_smul X)
  exact h.hasFDerivAt.hasFDerivWithinAt

/-- The covering group has finitely many connected components whenever a
minimal Iwasawa pair is given. -/
theorem finite_connectedComponents_cover (hp : IsFiniteCentralCover p)
    (P : ParabolicPair R) (hP : IsMinimalParabolicPair P) : Finite (ConnectedComponents E) := by
  let := R.coverChartedSpace p hp
  let : LocallyConnectedSpace E := ChartedSpace.locallyConnectedSpace R.lieAlgebra E
  let : CompactSpace (R.coverMaximalCompact p) := isCompact_iff_compactSpace.mp
    (R.isCompact_coverMaximalCompact p hp)
  let f : R.coverMaximalCompact p → ConnectedComponents E :=
    fun k => ConnectedComponents.mk (k : E)
  have hf : Continuous f := ConnectedComponents.continuous_coe.comp continuous_subtype_val
  have hsurj : Surjective f := by
    intro c
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    let Φ := P.coverKANHomeomorph p hp hP
    obtain ⟨⟨k, X, Y⟩, rfl⟩ := Φ.surjective g
    let γ : ℝ → E := fun t => Φ (k, t • X, t • Y)
    have hγ : Continuous γ :=
      Φ.continuous.comp (continuous_const.prodMk
        ((continuous_id.smul continuous_const).prodMk (continuous_id.smul continuous_const)))
    have h₀ : γ 0 = (k : E) := by
      simp [γ, Φ, P.coverKANHomeomorph_eq p hp hP, ParabolicPair.coverKANMap,
        P.coverA_zero p hp, R.coverExp_zero p hp]
    have h₁ : γ 1 = Φ (k, X, Y) := by simp [γ]
    refine ⟨k, (ConnectedComponents.coe_eq_coe'.mpr ?_).symm⟩
    rw [← h₁, ← h₀]
    exact (isPreconnected_range hγ).subset_connectedComponent (Set.mem_range_self 0)
      (Set.mem_range_self 1)
  have hcompact := isCompact_range hf
  rw [hsurj.range_eq] at hcompact
  let : CompactSpace (ConnectedComponents E) := ⟨hcompact⟩
  exact finite_of_compact_of_discrete

end Langlands.RealReductive.RealReductiveGroup
