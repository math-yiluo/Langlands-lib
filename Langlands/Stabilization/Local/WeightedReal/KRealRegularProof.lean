import Langlands.Stabilization.Local.WeightedReal.KRealRegular
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular

/-! # Continuity and support of the regular K-space evaluations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open Langlands.Analysis SimultaneousTransfer GeometricTransfer KOrbital Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Stage

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (D : SourceData α) (M : ArchIntegrals.Neutral D) (h : ArchIntegrals.SourceConverges D V)
  (p : Regular α)

local notation "U" => ArchTest.source 𝓘(ℝ, V) (rationalPoints G)

private theorem stage_bound (K : Compacts (rationalPoints G)) :
    ∃ c : ℝ, ∀ f : (U).stage K, ‖ArchIntegrals.source D M V h p f.val‖ ≤
      c * ‖(U).derivatives f.val [] K‖ := by
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space ℝ G
  let _ : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace ℝ G
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, V)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset K.isCompact
  obtain ⟨b, hb, hz, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, V)
    (n := ⊤) K.isCompact.isClosed hKL
  let g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) :=
    ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
      HasCompactSupport.of_support_subset_isCompact hL (by
        intro x hx
        by_contra hxl
        exact hx (by simp only [hz x hxl, Complex.ofReal_zero]))⟩
  let w := weightedOrbit (rationalTwist α) p.val le_rfl D.ω
  let a := (targetRoot p : ℂ) * ArchIntegrals.index D M p
  refine ⟨‖a‖ * (∫ x, ‖w g.val x‖ ∂(D.orbit p).ν), fun f => ?_⟩
  let B := ‖(U).derivatives f.val [] K‖
  change ‖a * (∫ x, w f.val.val x ∂(D.orbit p).ν)‖ ≤ _
  rw [norm_mul, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le ((h p g).norm.mul_const B)
  refine Eventually.of_forall fun t => ?_
  induction t using Quotient.inductionOn with
  | _ x =>
    dsimp only [w, weightedOrbit]
    split
    · let y := (rationalTwist α).conj x p.val
      change ‖(D.ω x : ℂ) * f.val.val y‖ ≤ ‖(D.ω x : ℂ) * (b y : ℂ)‖ * B
      by_cases hy : y ∈ K
      · rw [hb.self_of_nhdsSet y hy, Complex.ofReal_one, mul_one, norm_mul]
        exact mul_le_mul_of_nonneg_left (ArchTest.source_norm_le 𝓘(ℝ, V) K f [] y) (norm_nonneg _)
      · have hf : y ∉ tsupport f.val.val := fun hfy => hy (f.property hfy)
        rw [image_eq_zero_of_notMem_tsupport hf, mul_zero, norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · simp

private theorem source_continuous :
    Continuous[(U).topology, _] (ArchIntegrals.source D M V h p) := by
  apply ((U).continuous_iff _).mpr
  intro K
  let _ := (U).stageTopology K
  let P := (U).derivatives.comp ((U).stage K).subtype
  let _ : IsTopologicalAddGroup ((U).stage K) := isTopologicalAddGroup_induced P
  let F := (ArchIntegrals.source D M V h p).comp ((U).stage K).subtype
  obtain ⟨c, hc⟩ := stage_bound V D M h p K
  have hP : Continuous P := continuous_induced_dom
  have hw : Continuous (fun f => c * ‖P f [] K‖) :=
    continuous_const.mul ((continuous_apply K).comp ((continuous_apply []).comp hP)).norm
  change Continuous F
  refine continuous_of_tendsto_nhds_zero F ?_
  apply squeeze_zero_norm (a := fun f => c * ‖P f [] K‖) hc
  simpa using hw.tendsto 0

end Stage

private theorem continuous_component {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    (c : KOrbital.Component α) (p : Regular α) : Continuous (c.orbital.tests.eval p) := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  apply (c.orbital.continuous_iff _).mpr
  exact source_continuous c.V c.D c.M c.h p

variable {K : MW.KSpace} (C : KOrbital.Data K) (i : K.family.Index) (p : Regular (K.θ i))

private theorem transport_refl (x : Geometric.barSpec ℝ ⟶ (K.family.component i).G.X) :
    K.maps.transport i i (𝟙 _) x = x := by
  have h (y : Geometric.barSpec ℝ ⟶ (K.family.component i).G.X) :
      (K.frame.ψ i i).toFun (𝟙 _) y = y :=
    ((K.frame.ψ i i).toFun (𝟙 _)).injective (K.frame.comp i i i (𝟙 _) y).symm
  have he := K.maps.compose i i i
  rw [h] at he
  have hs : K.maps.shift i i = 1 :=
    mul_right_cancel (he.symm.trans (one_mul _).symm)
  change (K.frame.ψ i i).toFun (𝟙 _) x * (𝟙 _ ≫ K.maps.shift i i) = x
  rw [h, Category.id_comp, hs, mul_one]

private theorem regular_locus :
    kRegularOrbit C i p ⊆ locus (stableClass K ⟨i, p.val⟩) := by
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
  let G := (K.family.component i).G
  let y := (rationalTwist (K.θ i)).conj x p.val
  have hy : TwistedSemisimple (K.θ i) y :=
    (p.property.some.transport (G.innerIso x) (adjointAt_conj _ _ _)).semisimple
  have hc : K.Conjugate ⟨i, p.val⟩ ⟨i, y⟩ := by
    refine ⟨(G.constantPoint x _)⁻¹, ?_⟩
    change K.maps.transport i i (𝟙 _) (G.constantPoint (x⁻¹ * p.val *
      (x ≫ (K.θ i).hom.hom.hom)) _) = _
    rw [transport_refl, constantPoint_mul, constantPoint_mul, constantPoint_inv,
      ← constantPoint_comp, GrpObj.inv_comp, inv_inv]
  refine ⟨y, ⟨hy, hc⟩, hy, 1, Subgroup.one_mem _, ?_, one_mul _⟩
  intro n ρ
  rw [map_one]
  change IsNilpotent ((1 : Matrix (Fin n) (Fin n) ℝ) - 1)
  rw [sub_self]
  exact ⟨1, pow_one _⟩

private theorem regular_support (δ : KOrbital.I C →L[ℂ] ℂ)
    (he : δ.toLinearMap = (invariant C).tests.eval ⟨i, p⟩) :
    δ ∈ (invariant C).supported (kRegularOrbit C i p) ∧
      δ ∈ atClass C ⟨i, p.val⟩ := by
  have hs : δ ∈ (invariant C).supported (kRegularOrbit C i p) := by
    let _ := (C i).affine
    let _ := (C i).affineHom
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    intro f hf
    change δ.toLinearMap ((invariant C).proj f) = 0
    rw [he]
    refine (KOrbital.eval_proj C f i p).trans ?_
    have hz : sourceOrbital (V := (C i).V) (C i).D p (f i) = 0 := by
      apply ArchIntegrals.orbital_zero (rationalTwist (K.θ i)) p.val (C i).D.ω ((C i).D.orbit p)
      intro x
      exact image_eq_zero_of_notMem_tsupport (f := (invariant C).value f)
        (x := ⟨i, (rationalTwist (K.θ i)).conj x p.val⟩)
        (fun hx => Set.disjoint_left.mp hf hx ⟨_, ⟨x, Subgroup.mem_top _, rfl⟩, rfl⟩)
    rw [hz, mul_zero]
  refine ⟨hs, ⟨{⟨i, p.val⟩}, Set.finite_singleton _, ?_⟩,
    (invariant C).supported_mono (regular_locus C i p) hs⟩
  exact (invariant C).supported_mono (fun _ hx =>
    Set.mem_iUnion₂.mpr ⟨⟨i, p.val⟩, rfl, hx⟩) hs

/-- Strongly regular evaluation in the geometric dual of the K-space. -/
theorem kRealRegular : KRealRegularStatement := by
  intro K C
  constructor
  · intro i p O
    refine ⟨?_, regular_support C i p, ?_⟩
    · have hc : Continuous ((invariant C).tests.eval ⟨i, p⟩) :=
        ((continuous_component (C i) p).comp ((continuous_apply i).comp (equiv C).continuous)).congr
          (fun y => (KOrbital.eval C y i p).symm)
      refine ⟨⟨_, hc⟩, rfl, fun δ he => ContinuousLinearMap.ext fun y => ?_⟩
      exact LinearMap.congr_fun he y
    · intro δ he m f
      let y := testCoord C (KOrbital.I C) f
      change (m (vector C) • δ.val) y = m (vector C) * (invariant C).tests.eval ⟨i, p⟩ y
      rw [smul_apply, smul_eq_mul, ← he]
      rfl
  · intro R
    apply Submodule.span_le.mpr
    rintro δ ⟨⟨i, p⟩, hp, he⟩
    exact le_iSup₂ (f := fun q (_ : q ∈ R) => atClass C ⟨q.1, q.2.val⟩) ⟨i, p⟩ hp
      (regular_support C i p δ he).2

end Langlands.Stabilization.Local.WeightedReal
