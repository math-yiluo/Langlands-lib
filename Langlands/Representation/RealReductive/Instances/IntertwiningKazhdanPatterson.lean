import Langlands.Representation.RealReductive.IntertwiningStatements
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement

/-! # Real intertwining integrals for the Kazhdan–Patterson double cover at a real place

The adelic Kazhdan–Patterson cover of `GL_r` over a number field `K`
(`Langlands.KazhdanPatterson.WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, the cover of
`Langlands.KazhdanPatterson.KPEisensteinContinuationStatement`) has at each place `v` a local
central extension `(D.localCocycle v).Extension` of `GL_r(K_v)` by `μ_n(K)`. At a real place
`w` and for `n = 2`, composing its projection with the isomorphism `GL_r(K_w) ≅ GL_r(ℝ)`
induced by `K_w ≅ ℝ` gives a finite central covering of `GL_r(ℝ)`
(`isFiniteCentralCover_kpRealPlaceProjection`), the real double cover. This module states the
convergence, meromorphic continuation and composition statements for it.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.KazhdanPatterson NumberField KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

universe u w u₂

section Generic

variable {K : Type u} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsReal) (r : ℕ)

/-- The isomorphism `GL_r(K_v) ≅ GL_r(ℝ)` of topological groups at a real place `v`, induced by
the isomorphism `K_v ≅ ℝ` of the completion with the reals
(`NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal`). -/
def realPlaceGLEquiv :
    Langlands.GeneralLinear r (placeCompletion K (Sum.inr v)) ≃ₜ* Langlands.GeneralLinear r ℝ where
  toMulEquiv :=
    Units.mapEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal hv).mapMatrix.toMulEquiv
  continuous_toFun :=
    Continuous.units_map _
      (continuous_id.matrix_map (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous)
  continuous_invFun :=
    Continuous.units_map _
      (continuous_id.matrix_map
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous)

variable {n : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
  [TopologicalSpace (D.localCocycle (Sum.inr v)).Extension]

/-- The local cover at the real place `v`, projected to `GL_r(ℝ)`: the projection of
`(D.localCocycle v).Extension` onto `GL_r(K_v)` followed by `realPlaceGLEquiv`. -/
def kpRealPlaceProjection :
    (D.localCocycle (Sum.inr v)).Extension →* Langlands.GeneralLinear r ℝ :=
  (realPlaceGLEquiv hv r).toMulEquiv.toMonoidHom.comp (projection (D.localCocycle (Sum.inr v)))

omit [Finite A] [TopologicalSpace (D.localCocycle (Sum.inr v)).Extension] in
theorem ker_kpRealPlaceProjection :
    (kpRealPlaceProjection hv r D).ker = (projection (D.localCocycle (Sum.inr v))).ker := by
  ext x
  simp only [MonoidHom.mem_ker, kpRealPlaceProjection, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom]
  exact (realPlaceGLEquiv hv r).toMulEquiv.map_eq_one_iff

/-- **The local Kazhdan–Patterson cover at a real place is a finite central covering of
`GL_r(ℝ)`**, given that its projection to `GL_r(K_v)` is a local homeomorphism (the topology
hypothesis of `KPEisensteinContinuationStatement`): the kernel is the image of the finite
coefficient group, which is central. -/
theorem isFiniteCentralCover_kpRealPlaceProjection
    (hπ : IsLocalHomeomorph (projection (D.localCocycle (Sum.inr v)))) :
    IsFiniteCentralCover (kpRealPlaceProjection hv r D) where
  surjective :=
    (realPlaceGLEquiv hv r).surjective.comp
      (NormalizedTwoCocycle.Extension.projection_surjective _)
  isLocalHomeomorph := (realPlaceGLEquiv hv r).toHomeomorph.isLocalHomeomorph.comp hπ
  finite_ker := by
    rw [ker_kpRealPlaceProjection, ← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact Set.finite_range _
  ker_le_center := by
    rw [ker_kpRealPlaceProjection, ← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    rintro _ ⟨a, rfl⟩
    exact CentralTwoCocycle.inl_mem_center _ a

end Generic

/-- **Intertwining integrals for the real Kazhdan–Patterson double cover.** For a number field
`K` with a primitive square root of unity (`n = 2`), the data `c, hc, ρ, J, hJ, s, hs` of the
adelic Kazhdan–Patterson cover `D = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and the
topologies on its local extensions as in `KPEisensteinContinuationStatement`, and a real place
`w`, the covering `kpRealPlaceProjection` of `GL_r(ℝ)` at `w` satisfies
`RealIntertwiningStatements`: for every parabolic pair, every continuous finite-dimensional
representation `σ` of `M̃` (genuine or not) and all Weyl elements, the intertwining integrals
converge, continue meromorphically and compose. -/
def KPRealPlaceIntertwiningStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K]
    (hζ : (primitiveRoots 2 K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity 2 K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) 2,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (w : InfinitePlace K) (hw : w.IsReal),
    RealIntertwiningStatements.{0, 0, u, u₂} (glReal r)
      (kpRealPlaceProjection hw r (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))

/-- The general statements give the statement for the real Kazhdan–Patterson double cover. -/
theorem kpRealPlaceIntertwiningStatement_of
    (h₁ : RealIntertwiningConvergenceStatement.{0, 0, u, u₂})
    (h₂ : RealIntertwiningMeromorphicContinuationStatement.{0, 0, u, u₂})
    (h₃ : RealIntertwiningCompositionStatement.{0, 0, u, u₂}) :
    KPRealPlaceIntertwiningStatement.{u, u₂} := by
  intro K _ _ hζ r c hc ρ J hJ s hs _ _ hπ w hw
  exact realIntertwiningStatements_of _ _ h₁ h₂ h₃
    (isFiniteCentralCover_kpRealPlaceProjection hw r _ (hπ (Sum.inr w)))

end Langlands.RealReductive
