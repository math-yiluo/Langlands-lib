import Langlands.Covering.KazhdanPatterson.KPArchCentralLabelsStatement
import Langlands.Covering.KazhdanPatterson.KPArchCentralScalarProof
import Langlands.Covering.KazhdanPatterson.KPPositiveSummandTraceProof
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Archimedean
open Langlands.Geometry.Manifold Langlands.TraceFormula KPTraceCoverData
open scoped Manifold ContDiff _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence
open Langlands.QuotientIntegration Langlands.Covering.CentralCover _root_.Topology
open private countable_orthogonal from Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
open private joint_unitary from Langlands.Covering.KazhdanPatterson.KPPositiveSummandTraceProof

private theorem integrated_subspace
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hc : IsContinuousRepresentation π)
    (P : Submodule ℂ H) [CompleteSpace P] (σ : G →* (P →L[ℂ] P))
    (hs : IsContinuousRepresentation σ) (hi : ∀ g x, (σ g x : H) = π g (x : H))
    (μ : Measure G) [μ.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, E) G) (x : P) :
    (integratedManifoldTestAction 𝓘(ℝ, E) σ hs μ f x : H) =
      integratedManifoldTestAction 𝓘(ℝ, E) π hc μ f (x : H) := by
  have hx : Continuous fun g => σ g x := hs.comp (continuous_id.prodMk continuous_const)
  have h : Integrable (fun g => (f : G → ℂ) g • σ g x) μ :=
    (f.contMDiff.continuous.smul hx).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  change P.subtypeL (∫ g, (f : G → ℂ) g • σ g x ∂μ) = _
  rw [← P.subtypeL.integral_comp_comm h, integratedManifoldTestAction_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => congrArg (fun y : H => (f : G → ℂ) g • y) (hi g x)

private theorem encode_joint {X Z : Type} {B : Set X} [Countable B]
    (d₀ : X → ℝ) (ev : B → Z → ℂ) :
    ∃ (d : X → ℝ) (b : ℝ → ℝ) (v : ℝ → Z → ℂ),
      ∀ x : B, b (d x) = d₀ x ∧ v (d x) = ev x := by
  let χ (x : B) := (d₀ x, ev x)
  let : Countable (Set.range χ) := (Set.countable_range χ).to_subtype
  obtain ⟨u,hu⟩ := exists_injective_nat (Set.range χ)
  let e (z : Set.range χ) : ℝ := u z
  have he : Function.Injective e := fun i j h => hu (Nat.cast_injective (R := ℝ) h)
  let m (x : B) := e (Set.rangeFactorization χ x)
  let d := Function.extend (Subtype.val : B → X) m 0
  let a := Function.extend e (Subtype.val : Set.range χ → _) 0
  refine ⟨d,fun r => (a r).1,fun r => (a r).2,fun x => ?_⟩
  have hd : d x = m x := Subtype.val_injective.extend_apply m 0 x
  have ha : a (m x) = χ x := he.extend_apply _ _ (Set.rangeFactorization χ x)
  dsimp only
  rw [hd,ha]
  exact ⟨rfl,rfl⟩

/-- Refine weak central labels by the scalars of the archimedean enveloping
centre and pass the integrated equations to closed genuine fibres. -/
theorem kpArchCentralLabels : KPArchCentralLabelsStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ E _ _ _ _ _ _ _ hG U ν hν hfin B hB ho
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) Γ := LieGroup.of_le (n := ∞) (by simp)
  let A := C.datum.cocycle.Extension
  let p := (AdelicGL.infinite K 2).toMonoidHom.comp (kpNumberFieldAdelicProjection C.datum)
  have hgen : ∀ x : A, ∃ a b, x = Γ.subtype a * b ∧ ∀ g, Commute b (Γ.subtype g) := by
    intro x
    have hp := (kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj).1
    obtain ⟨a,ha⟩ := hp.surjective (p x)
    change p a.val = p x at ha
    refine ⟨a, a.val⁻¹ * x, (mul_inv_cancel_left a.val x).symm, fun g => ?_⟩
    apply (kpCommute_archimedean_finite C.datum g.val _ g.property ?_).symm
    change p (a.val⁻¹ * x) = 1
    rw [map_mul, map_inv, ha, inv_mul_cancel]
  obtain ⟨d₀,horb,w,hw⟩ := exists_traceCentralLabels C ν hν B hB ho
  let : Countable B := by
    let : BorelSpace (KPAutomorphicQuotient C.datum C.rationalLift) := ⟨rfl⟩
    let : _root_.AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
      have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
      infer_instance
    let := (isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj).secondCountableTopology
    let := (leftQuotient_isOpenQuotientMap (kpAutomorphicSubgroup C.datum C.rationalLift)).secondCountableTopology
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    let : MeasurableSpace.CountablyGenerated (KPAutomorphicQuotient C.datum C.rationalLift) := inferInstance
    let : SecondCountableTopology (Lp ℂ 2 ν) := Lp.SecondCountableTopology
    exact countable_orthogonal (fun X h => (hB X h).2.1) ho
  let R := kpL2RightOperator ν hν
  let π := R.comp Γ.subtype
  have hc : IsContinuousRepresentation π := joint_unitary π
    (fun g => (kpL2RightTranslate ν hν g.val).norm_map)
    (fun x => (horb x).comp continuous_subtype_val)
  have h (X : B) := hB X X.property
  let (X : B) : CompleteSpace X.val := (h X).1.completeSpace_coe
  let ρ (X : B) := restrictAction R X.val (h X).2.2.1
  have hu (X : B) : ∀ g x y, ⟪ρ X g x, ρ X g y⟫_ℂ = ⟪x,y⟫_ℂ :=
    restrictAction_inner R X.val (h X).2.2.1 (fun g => (kpL2RightTranslate ν hν g).inner_map_map)
  have hi (X : B) : IsTopologicallyIrreducible (ρ X) :=
    ⟨Submodule.nontrivial_iff_ne_bot.mpr (h X).2.1,
      restrictAction_irreducible R X.val (h X).2.2.1 (h X).2.2.2⟩
  have hs (X : B) : IsContinuousRepresentation ((ρ X).comp Γ.subtype) :=
    joint_unitary _ (fun g x => (kpL2RightTranslate ν hν g.val).norm_map x.val)
      (fun x => ((horb x.val).comp continuous_subtype_val).subtype_mk _)
  let Z := {z : U // ∀ u, Commute z u}
  choose ev hev using fun (X : B) (z : Z) =>
    kpArchCentralScalar E Γ hG A Γ.subtype hgen X.val (ρ X) (hs X) (hu X) (hi X) z.val z.property
  obtain ⟨d,b,v,hd⟩ := encode_joint d₀ ev
  refine ⟨d,⟨horb,fun a => w (b a),fun X hX hx => ?_⟩,fun z hz => ?_⟩
  · have hh : b (d X) = d₀ X := (hd ⟨X,hX⟩).1
    dsimp only
    rw [hh]
    exact hw X hX hx
  refine ⟨fun a => v a ⟨z,hz⟩, ?_⟩
  intro a B₀ hB₀ σ hσ _ _ μ _ L f
  let M := kpLabelSpace hν C.ε.val B₀ d a
  let F := integratedManifoldTestAction 𝓘(ℝ, E) π hc μ
  let f' := leftRegularTestEnvelopingAction 𝓘(ℝ, E) z f
  let c := v a ⟨z,hz⟩
  let T := F f' - c • F f
  have hker : M ≤ T.ker := by
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun X hX => ?_) T.isClosed_ker
    let Y : B := ⟨X,hB₀ hX.1⟩
    have he : c = ev Y ⟨z,hz⟩ := by
      change v a _ = _
      rw [← hX.2.2, (hd Y).2]
    intro x hx
    let y : Y.val := ⟨x,hx⟩
    have hsub := integrated_subspace (E := E) π hc Y.val _ (hs Y) (fun _ _ => rfl) μ
    change F f' x - c • F f x = 0
    apply sub_eq_zero.mpr
    change F f' (y : Lp ℂ 2 ν) = c • F f (y : Lp ℂ 2 ν)
    dsimp only [F]
    rw [← hsub f' y, ← hsub f y, he]
    exact congrArg Subtype.val (DFunLike.congr_fun (hev Y ⟨z,hz⟩ μ f) y)
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  have hsub := integrated_subspace (E := E) π hc M σ hσ (fun _ _ => rfl) μ
  change (L f' x : Lp ℂ 2 ν) = c • (L f x : Lp ℂ 2 ν)
  dsimp only [L]
  rw [hsub f' x, hsub f x]
  exact sub_eq_zero.mp (show F f' x - c • F f x = 0 from hker x.property)

end Langlands.KazhdanPatterson
