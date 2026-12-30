import Langlands.Stabilization.Ordinary.HeightRows
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.Rational.PointTopology

/-! # Continuous ambient functions for the auxiliary height rows -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Geometry.Manifold
open scoped Classical CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Ordinary.HeightRows

attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F]

/-- Choose an atlas on the rational points for which every regular evaluation
followed by the embedding in `ℂ` is smooth. -/
private theorem exists_plot_atlas {k : Type} [RCLike k] (C : Component k) (c : k →+* ℂ)
    (hc : Isometry c) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : ChartedSpace E C.points),
      C.G.CoordinateSmooth (CommAlgCat.of k k) c 𝓘(ℝ, E)
        (fun x : C.points => GaloisPointComparison.rationalCoeffEquiv k C.G x) := by
  let := C.reductive.affineScheme
  let : TopologicalSpace (C.G.affinePoints (CommAlgCat.of k k)) :=
    C.G.affinePointsTopologicalSpace _
  let E := Fin C.reductive.smoothDimension → k
  let := General.affineBaseChangeChartedSpace k k C.G C.reductive.smoothDimension_spec
  let b := rationalPointsAffineHomeomorph C.G
  let := pullbackChartedSpace (H := E) b
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  have hb := (General.affineBaseChange_contMDiff_iff_coordinateSmooth k k C.G
    𝓘(ℝ, E) C.reductive.smoothDimension_spec b).mp (contMDiff_pullback_toFun 𝓘(ℝ, E) ∞ b)
  have he (x : C.points) : GaloisPointComparison.rationalCoeffEquiv k C.G x = b x :=
    GaloisPointComparison.rationalCoeffEquiv_eq k C.G x
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_⟩
  simp_rw [he]
  exact fun a => L.contDiff.contMDiff.comp (hb a)

private theorem exists_infinite_plot_atlas (w : NumberField.InfinitePlace F)
    (C : Component (AtPlace F (.inl w))) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : ChartedSpace E C.points),
      C.G.CoordinateSmooth (CommAlgCat.of (AtPlace F (.inl w)) (AtPlace F (.inl w)))
        (NumberField.InfinitePlace.Completion.extensionEmbedding w) 𝓘(ℝ, E)
        (fun x : C.points => GaloisPointComparison.rationalCoeffEquiv (AtPlace F (.inl w)) C.G x) := by
  let : RCLike w.Completion := InfinitePlaceGroupPoints.completionRCLike F w
  exact exists_plot_atlas (k := w.Completion) C _
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w)

/-- Apply joint smoothness to the identity plot, using the product of the
individual real atlases. -/
theorem continuous_joint (A : InfiniteData F) (j : A.Label) (f : A.componentTests j) :
    Continuous f.val := by
  choose E norm space atlas h using
    fun w : NumberField.InfinitePlace F => exists_infinite_plot_atlas w ((A w).C (j w))
  let := norm
  let := space
  let := atlas
  let M := fun w => ((A w).C (j w)).points
  let := finitePiChartedSpace E M
  have hp : A.IsPlot (E := ∀ w, E w) j (id : A.Points j → A.Points j) := by
    intro w K G a
    have hw := (contMDiff_finitePi_iff E M 𝓘(ℝ, ∀ w, E w) ∞ id).mp contMDiff_id w
    exact (h w a).comp hw
  exact (f.property.1 (∀ w, E w) (A.Points j) id hp).continuous

open RealizedTests

section Evaluation

variable {G : GlobalKGroup F} {Y : GlobalCentralTorus G}
    (Lv : TransferLevels G) (χ : Y.Character) {V : Finset (Place F)}
    (harch : ∀ w, Sum.inl w ∈ V) (j : G.Indices V)

/-- Continuity on the full component, before imposing the height condition. -/
theorem continuous_pointEval (f : (Lv.tests χ).At V) :
    Continuous (fun x : G.ComponentPoints V j =>
      (LocalLabels.ofLevels Lv χ).pointEval harch j x f) := by
  induction f using PiTensorProduct.induction_on with
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | smul_tprod a u =>
    simp only [map_smul, smul_eq_mul, LocalLabels.pointEval_tprod]
    apply continuous_const.mul
    apply continuous_finsetProd
    rintro ⟨_ | p, hp⟩ _
    · exact (continuous_joint (Lv.tests χ).infinite (fun w => j ⟨.inl w, harch w⟩)
        (u ⟨none, hp⟩ _)).comp (continuous_pi fun w => continuous_apply (⟨.inl w, harch w⟩ : V))
    · let v : V := ⟨.inr p, (some_mem_blocks V p).mp hp⟩
      have ht : IsLocallyConstant (u ⟨some p, hp⟩ (j v)).val :=
        (u ⟨some p, hp⟩ (j v)).property.1
      exact ht.continuous.comp (continuous_apply v)

/-- At any single place the nonzero locus of the ambient evaluation is
contained in the central translates of a compact set. -/
theorem pointEval_compact_at (f : (Lv.tests χ).At V) (v : V) :
    ∃ K : Set ((G.localGroup v.val).component (j v)).points, IsCompact K ∧
      ∀ x : G.ComponentPoints V j, (LocalLabels.ofLevels Lv χ).pointEval harch j x f ≠ 0 →
        ∃ z, (∀ g, Commute z g) ∧ ∃ y ∈ K, z * y = x v := by
  induction f using PiTensorProduct.induction_on with
  | add f g hf hg =>
    obtain ⟨K, hK, hk⟩ := hf
    obtain ⟨L, hL, hl⟩ := hg
    refine ⟨K ∪ L, hK.union hL, fun x hx => ?_⟩
    by_cases h : (LocalLabels.ofLevels Lv χ).pointEval harch j x f = 0
    · rw [map_add, h, zero_add] at hx
      obtain ⟨z, hz, y, hy, e⟩ := hl x hx
      exact ⟨z, hz, y, Or.inr hy, e⟩
    · obtain ⟨z, hz, y, hy, e⟩ := hk x h
      exact ⟨z, hz, y, Or.inl hy, e⟩
  | smul_tprod a u =>
    have hfactor (x : G.ComponentPoints V j)
        (hx : (LocalLabels.ofLevels Lv χ).pointEval harch j x (a • PiTensorProduct.tprod ℂ u) ≠ 0)
        (b : ↥(blocks V)) : (LocalLabels.ofLevels Lv χ).block harch j x b (u b) ≠ 0 := by
      rw [map_smul, smul_eq_mul, LocalLabels.pointEval_tprod] at hx
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) _ (Finset.mem_univ b)
    rcases v with ⟨w | p, hv⟩
    · let b : ↥(blocks V) := ⟨none, none_mem_blocks V⟩
      let i : (Lv.tests χ).infinite.Label := fun w => j ⟨.inl w, harch w⟩
      obtain ⟨K, hK, hs⟩ := (u b i).property.2.2.2
      refine ⟨(fun y => y w) '' K, hK.image (continuous_apply w), fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := hs (fun w => x ⟨.inl w, harch w⟩) (hfactor x hx b)
      refine ⟨((Lv.tests χ (.inl w)).embed (i w) (z w))⁻¹,
        fun g => ((Lv.tests χ (.inl w)).central (i w) (z w) g).inv_left,
        _, Set.mem_image_of_mem _ hz, ?_⟩
      exact inv_mul_cancel_left _ _
    · let b : ↥(blocks V) := ⟨some p, (some_mem_blocks V p).mpr hv⟩
      let i := j ⟨.inr p, hv⟩
      obtain ⟨K, hK, hs⟩ := (u b i).property.2.2
      refine ⟨K, hK, fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := hs (x ⟨.inr p, hv⟩) (hfactor x hx b)
      exact ⟨((Lv.tests χ (.inr p)).embed i z)⁻¹,
        fun g => ((Lv.tests χ (.inr p)).central i z g).inv_left, _, hz, inv_mul_cancel_left _ _⟩

end Evaluation

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
    {ζ : Z.Character}

/-- A continuous extension to the designated component with compact support
modulo the center in each local coordinate. -/
theorem exists_targetAmbient (T : TransferSetup R ζ) (V : Finset (Place F))
    (harch : ∀ w, Sum.inl w ∈ V) (g : T.target.At V) :
    ∃ f : (∀ v : V, ((T.target v.val).C ()).points) → ℂ, Continuous f ∧
      (∀ x (hx : x ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index)),
        targetRealize T V harch g ⟨_, ⟨x, hx⟩⟩ = f x) ∧
      ∀ v : V, ∃ K : Set ((T.target v.val).C ()).points, IsCompact K ∧
        ∀ x, f x ≠ 0 → ∃ z, (∀ g, Commute z g) ∧ ∃ y ∈ K, z * y = x v := by
  let j := T.aux.H.indices V T.aux.index
  let u := TargetLevels.toLevels T V g
  exact ⟨fun x => (LocalLabels.ofLevels T.targetLevels T.targetCharacter).pointEval harch j x u,
    continuous_pointEval T.targetLevels T.targetCharacter harch j u, fun _ _ => rfl,
    pointEval_compact_at T.targetLevels T.targetCharacter harch j u⟩

end Langlands.Stabilization.Ordinary.HeightRows
