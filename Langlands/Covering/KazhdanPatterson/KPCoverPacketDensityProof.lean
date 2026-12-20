import Langlands.Covering.KazhdanPatterson.KPCoverPacketDensityStatement
import Langlands.Covering.KazhdanPatterson.KPArchCentralLabelsProof
import Langlands.Covering.KazhdanPatterson.KPArchTraceDensityProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularGraphProof
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityProof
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
open Langlands.Analysis.OperatorIdeals
open scoped Classical
open Langlands.Global.ArchimedeanGL Langlands.RealReductive Langlands.LinearLieGroup
section
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
private theorem exists_hc_atlas {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (hR : R.IsInnerType)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (p : Γ →* G) (hp : IsFiniteCentralCover p) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : ChartedSpace F Γ) (_ : LieGroup 𝓘(ℝ, F) ∞ Γ), IsHarishChandraClass (G := Γ) 𝓘(ℝ, F) := by
  let := R.coverChartedSpace p hp
  have := R.lieGroup_cover p hp ∞
  exact ⟨R.lieAlgebra, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    kpCoverHarishChandra R hR p hp⟩
end

open scoped Matrix.Norms.Operator
open private change_atlas from Langlands.Covering.KazhdanPatterson.KPArchRegularGraphProof
open private ArchDensity.inner from Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityProof
attribute [local irreducible] IsTraceClass leftModulus operatorTrace
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8192

private theorem weight_smul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : Set (Submodule ℂ H)) (X : Submodule ℂ H)
    (c : ℂ) (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    kpDiscreteTraceWeight B (c • T) X = c * kpDiscreteTraceWeight B T X := by
  unfold kpDiscreteTraceWeight
  split
  next hx =>
    let : CompleteSpace X := hx.2.completeSpace_coe
    dsimp only
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact operatorTrace_smul _ _ (isTraceClass_compression X _ hT)
  next => simp

/-- A specified labelling is sufficient if its closed genuine fibres satisfy
the integrated eigenvalue equations in one Harish-Chandra atlas. -/
theorem kpCoverPacketDensity_of_central :
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [T2Space Γ] [SecondCountableTopology Γ] [ChartedSpace F Γ] [LieGroup 𝓘(ℝ, F) ∞ Γ],
    IsHarishChandraClass (G := Γ) 𝓘(ℝ, F) →
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) Γ := LieGroup.of_le (n := ∞) (by simp)
  let U := UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra 𝓘(ℝ, F) Γ)
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    (∀ z : U, (∀ u, Commute z u) → ∃ c : ℝ → ℂ,
    ∀ a : ℝ, ∀ B₀ ⊆ B,
    let π := (kpLabelAction hν C.ε.val B₀ d a).comp Γ.subtype
    ∀ (hc : IsContinuousRepresentation π) [MeasurableSpace Γ] [BorelSpace Γ]
      (μ : Measure Γ) [μ.IsHaarMeasure],
    let L := integratedManifoldTestAction 𝓘(ℝ, F) π hc μ
    ∀ f, L (leftRegularTestEnvelopingAction 𝓘(ℝ, F) z f) = c a • L f) →
    ∀ a : ℝ, ∀ B₀ ⊆ B,
    let H := kpLabelSpace hν C.ε.val B₀ d a
    let π := (kpLabelAction hν C.ε.val B₀ d a).comp Γ.subtype
    ∀ (hc : IsContinuousRepresentation π) (S T : H →L[ℂ] H)
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [T2Space Γ] [SecondCountableTopology Γ] [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ]
      [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure],
    let Test := ManifoldTestFunction 𝓘(ℝ, E) Γ
    let Z := fun b : Test => kpLabelExtension hν C.ε.val B₀ d a
      (S ∘L (integratedManifoldTestAction 𝓘(ℝ, E) π hc μ b ∘L T))
    ∀ (ι : Type) (i : ι → Submodule ℂ (Lp ℂ 2 ν)) (α : ι → ℂ) (P : ι → Test →ₗ[ℂ] ℂ),
      (∀ k, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
        (τ : Γ →* (V →L[ℂ] V)) (ht : IsContinuousRepresentation τ),
        (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x,y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
        ∀ b : Test, let L := integratedManifoldTestAction 𝓘(ℝ, E) τ ht μ b
                    IsTraceClass L ∧ P k b = operatorTrace L) →
    let u := fun (b : Test) k => if d (i k) = a then α k * P k b else 0
    (∀ b, IsTraceClass (Z b) ∧ (∀ k, kpDiscreteTraceWeight B (Z b) (i k) = u b k) ∧ Summable (u b)) →
    ∃ Θ : Γ → ℂ, LocallyIntegrable Θ μ ∧
      ∀ b : Test, HasSum (u b) (∫ x, b.val x * Θ x ∂μ) := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ F _ _ _ _ _ _ _ hG U ν hν B d he
  let p := kpPureArchimedeanProjection C.datum
  obtain ⟨hp,ht,hsc,-,-⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : LocallyCompactSpace Γ := hp.locallyCompactSpace
  intro a B₀ hB₀ H π hc S T E _ _ _ _ _ _ _ _ _ μ _ Test Z ι i α P hP u hu
  let A := ArchimedeanMatrix K 2
  let q := (archimedeanGLCoordinates K 2).toMonoidHom.comp p
  have hq : IsLocalHomeomorph q := (kpArchRegularApproximation K n hζ C).2.choose
  let TestF := ManifoldTestFunction 𝓘(ℝ, F) Γ
  let lift : TestF →ₗ[ℂ] Test := {
    toFun b := ⟨b.val, change_atlas (E := F) (F := E) (A := A) q hq b.val b.contMDiff,
      b.hasCompactSupport⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  let lower : Test → TestF := fun b =>
    ⟨b.val, change_atlas (E := E) (F := F) (A := A) q hq b.val b.contMDiff, b.hasCompactSupport⟩
  let β := fun k => if d (i k) = a then α k else 0
  let D := fun k => β k • (P k).comp lift
  have hD (k : ι) (b : TestF) : D k b = u (lift b) k := by
    simp only [D,β,u,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,ite_mul,zero_mul]
  refine (kpArchTraceDensity F Γ μ hG ι D ?_ ?_ ?_).elim fun Θ hΘ => ?_
  · intro k
    obtain ⟨V,v₁,v₂,v₃,τ,ht',hunit,hir,htr⟩ := hP k
    refine ⟨β k,V,v₁,v₂,v₃,τ,ht',hunit,hir,fun b => ?_⟩
    have hL : integratedManifoldTestAction 𝓘(ℝ, E) τ ht' μ (lift b) =
        integratedManifoldTestAction 𝓘(ℝ, F) τ ht' μ b := ContinuousLinearMap.ext fun _ => rfl
    have h := htr (lift b)
    dsimp only at h
    rw [hL] at h
    exact ⟨h.1,congrArg (β k * ·) h.2⟩
  · intro z hz
    obtain ⟨c,hc'⟩ := he z hz
    refine ⟨c a,fun k b => ?_⟩
    let : CompleteSpace F := FiniteDimensional.complete ℝ F
    have : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) Γ := LieGroup.of_le (n := ∞) (by simp)
    let b' := leftRegularTestEnvelopingAction 𝓘(ℝ, F) z b
    have hL (t : TestF) : integratedManifoldTestAction 𝓘(ℝ, E) π hc μ (lift t) =
        integratedManifoldTestAction 𝓘(ℝ, F) π hc μ t := ContinuousLinearMap.ext fun _ => rfl
    have hZ : Z (lift b') = c a • Z (lift b) := by
      dsimp only [Z,kpLabelExtension]
      rw [hL b', hL b, hc' a B₀ hB₀ hc μ b]
      simp only [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]
      rfl
    change D k b' = c a * D k b
    rw [hD, hD, ← (hu (lift b')).2.1 k, ← (hu (lift b)).2.1 k, hZ]
    exact weight_smul B (i k) _ _ (hu (lift b)).1
  · intro b
    exact (hu (lift b)).2.2.congr (fun k => (hD k b).symm)
  · refine ⟨Θ,hΘ.1,fun b => ?_⟩
    exact (hΘ.2.2 (lower b)).congr_fun (fun k => (hD k (lower b)).symm)
/-- Select central labels in the lifted reductive atlas. A diagonal trace
weight of the extended operator satisfies the same integrated central
equations, and the resulting sum density works in every atlas. -/
theorem kpCoverPacketDensity : KPCoverPacketDensityStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ ν hν hfin B hB ho
  let R := infiniteAdelicGLRealReductive K 2
  have hR : R.IsInnerType := ArchDensity.inner R rfl (archimedeanGLCoordinates K 2).surjective
  let p := kpPureArchimedeanProjection C.datum
  obtain ⟨hp,ht,hsc,-,-⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : LocallyCompactSpace Γ := hp.locallyCompactSpace
  obtain ⟨F, f₁, f₂, f₃, f₄, f₅, hG⟩ := exists_hc_atlas R hR p hp
  obtain ⟨d,hd,he⟩ := kpArchCentralLabels K n hζ C F hG ν hν B hB ho
  exact ⟨d,hd,kpCoverPacketDensity_of_central K n hζ C F hG ν hν B d he⟩

end Langlands.KazhdanPatterson
