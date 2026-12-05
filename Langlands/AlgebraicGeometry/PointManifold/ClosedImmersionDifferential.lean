import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent

/-! # Closed immersions have injective differentials on points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.CommutativeAlgebra.PointDerivation

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]

attribute [local instance] rationalSchemeTopology

/-- Along a family of points with injective differential at the origin, postcomposition by a
closed immersion still has injective differential at the origin. -/
theorem mfderiv_comp_injective_of_isClosedImmersion
    {X Y : Over (Spec (CommRingCat.of K))} {n m : ℕ}
    (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension m Y.hom)
    (f : X ⟶ Y) [IsClosedImmersion f.left]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace K E] {γ : E → RationalPoint K X}
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {L : E →L[K] (Fin n → K)}
    (hL : letI := smoothSchemePointCharts hX; HasMFDerivAt 𝓘(K, E) 𝓘(K, Fin n → K) γ 0 L)
    (hLi : Function.Injective L) :
    letI := smoothSchemePointCharts hY
    Function.Injective (mfderiv 𝓘(K, E) 𝓘(K, Fin m → K) (fun y => γ y ≫ f) 0) := by
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hY
  have hjγ : ContMDiffAt 𝓘(K, E) 𝓘(K, Fin m → K) ω (fun y => γ y ≫ f) 0 :=
    ((contMDiff_rationalSchemePointsMap hX hY f) (γ 0)).comp (0 : E) hγ
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  apply curveDerivationMap_injective hX hγ rfl hL hLi
  rw [map_zero]
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro t
  obtain ⟨t', rfl⟩ := f.left.stalkMap_surjective _ t
  obtain ⟨V, hV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf t'
  rw [Scheme.Hom.germ_stalkMap_apply]
  have hV' : (γ 0).left (IsLocalRing.closedPoint K) ∈ f.left ⁻¹ᵁ V := hV
  refine (curveDerivationMap_germ hX hγ rfl (v : E) hV' (f.left.app V b)).trans ?_
  change fderiv K (fun y => localValue X (f.left ⁻¹ᵁ V) (f.left.app V b) (γ y)) 0 v = 0
  simp_rw [← localValue_comp]
  have hg : ContMDiffAt 𝓘(K, Fin m → K) 𝓘(K, K) ω (localValue Y V b) (γ 0 ≫ f) :=
    contMDiffAt_of_pointEval hY V b (localValue Y V b) (fun p hp => localValue_of_mem b hp)
      (γ 0 ≫ f) hV
  have hcomp := mfderiv_comp (I := 𝓘(K, E)) (I' := 𝓘(K, Fin m → K)) (I'' := 𝓘(K, K))
    (0 : E) (hg.mdifferentiableAt (by simp)) (hjγ.mdifferentiableAt (by simp))
  have h : mfderiv 𝓘(K, E) 𝓘(K, K) (localValue Y V b ∘ fun y => γ y ≫ f) 0 v = 0 := by
    rw [hcomp]
    show mfderiv 𝓘(K, Fin m → K) 𝓘(K, K) (localValue Y V b) (γ 0 ≫ f)
      (mfderiv 𝓘(K, E) 𝓘(K, Fin m → K) (fun y => γ y ≫ f) 0 v) = 0
    rw [hv, map_zero]
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- Postcomposition by a closed immersion of smooth schemes has injective differential on
points. -/
theorem mfderiv_rationalSchemePointsMap_injective
    {X Y : Over (Spec (CommRingCat.of K))} {n m : ℕ}
    (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension m Y.hom)
    (f : X ⟶ Y) [IsClosedImmersion f.left] (p : RationalPoint K X) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts hY
    Function.Injective
      (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) (fun q : RationalPoint K X => q ≫ f) p) := by
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hY
  have := smoothSchemePointIsManifold hX
  let c := chartAt (Fin n → K) p
  let γ : (Fin n → K) → RationalPoint K X := fun y => c.symm (c p + y)
  have hpt : c p ∈ c.target := c.map_source (mem_chart_source _ p)
  have hγ0 : γ 0 = p := by
    simp only [γ, add_zero]
    exact c.left_inv (mem_chart_source _ p)
  have hev : ∀ᶠ y in 𝓝 (0 : Fin n → K), c p + y ∈ c.target :=
    ((continuous_const.add continuous_id).tendsto' (0 : Fin n → K) (c p) (by simp)).eventually_mem
      (c.open_target.mem_nhds hpt)
  have hγ : ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω γ 0 := by
    have h1 : ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
        (fun y : Fin n → K => c p + y) 0 :=
      contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.add contDiffAt_id)
    have h2 : ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω c.symm (c p + 0) := by
      rw [add_zero]
      exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hpt)
    exact h2.comp (0 : Fin n → K) h1
  have hL : HasMFDerivAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) γ 0
      (ContinuousLinearMap.id K (Fin n → K)) := by
    refine hasMFDerivAt_iff_chart.2 ⟨hγ.continuousAt, ?_⟩
    rw [hγ0]
    refine ((hasFDerivAt_id (0 : Fin n → K)).const_add (c p)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    exact c.right_inv hy
  have hinj := mfderiv_comp_injective_of_isClosedImmersion hX hY f hγ hL Function.injective_id
  have hj : MDifferentiableAt 𝓘(K, Fin n → K) 𝓘(K, Fin m → K)
      (fun q : RationalPoint K X => q ≫ f) (γ 0) :=
    ((contMDiff_rationalSchemePointsMap hX hY f) (γ 0)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : Fin n → K) hj (hγ.mdifferentiableAt (by simp))
  rw [hL.mfderiv] at hcomp
  rw [← hγ0]
  intro u v huv
  apply hinj
  change mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin m → K)
      ((fun q : RationalPoint K X => q ≫ f) ∘ γ) 0 u =
    mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ((fun q : RationalPoint K X => q ≫ f) ∘ γ) 0 v
  rw [hcomp]
  exact huv

end Langlands.AlgebraicGeometry.PointManifold
