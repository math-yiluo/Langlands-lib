import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallEmbedding

/-! # Transferring smooth sections by compact averages -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis
open Langlands.CompactRepresentativeWeights _root_.MeasureTheory Wall Function
open scoped _root_.Topology
open private eq_of_moments moment moment_apply eval_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanDetection

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

namespace WeylLift.Projection

variable {S T : ParabolicPair R} {W : WeylLift S T}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {x : P.ComplexDual} {s : S.ComplexDual} {J : w.Operator σ x} {U : W.Operator δ s}
  (p : Projection w W) [MeasurableSpace w.domain] [MeasurableSpace W.domain]
  [BorelSpace w.domain] [BorelSpace W.domain] {μ : Measure w.domain} {ξ : Measure W.domain}
  [SFinite μ] {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

set_option maxHeartbeats 800000 in
/-- A common Hilbert functional for each pair of compact averages identifies the
output of the refined integral with the proposed continuous function `Y`. -/
theorem transfer (hμ : w.MeasureLaw μ) (hp : MeasurePreserving p.push μ ξ)
    (hδ : δ.IsUnitary) (hw : Integrable (W.weight s) ξ)
    (hJ : w.Realizes μ J) (hU : W.Realizes ξ U)
    (ρ : Measure K) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ]
    (m : K → Q.zeroLeviSubgroup) (hm : Continuous m) (h1 : m 1 = 1)
    (hk : ∀ k, (m k : G) ∈ R.maximalCompact)
    (F : P.normalizedInductionSmooth σ x) (H : S.normalizedInductionSmooth δ s)
    (Y : G → δ.Space) (hY : Continuous Y)
    (ha : ∀ (d : δ.Space →L[ℂ] ℂ) (t : C(K, ℂ)), IsLeftFinite t → ∃ L : σ.Space →L[ℂ] ℂ,
      (∀ g : G, (∫ k, t k * d (H.val (g * (w.levi (m k) : G))) ∂ρ) = L (F.val g)) ∧
      (∀ g : G, (∫ k, t k * d (Y (g * (m k : G))) ∂ρ) = L ((J F).val g))) :
    (U H).val = Y := by
  funext g
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro d
  have hc : Continuous fun k => g * (m k : G) := continuous_const.mul (continuous_subtype_val.comp hm)
  have hc' := ParabolicPair.continuous_of_mem_normalizedInductionSmooth (U H).property
  have eq := eq_of_moments ρ (d.continuous.comp (hc'.comp hc)) (d.continuous.comp (hY.comp hc))
  have h (t : C(K, ℂ)) (ht : IsLeftFinite t) :
      (∫ k, t k * d ((U H).val (g * (m k : G))) ∂ρ) = ∫ k, t k * d (Y (g * (m k : G))) ∂ρ := by
    obtain ⟨L, hL, hL'⟩ := ha d t ht
    rw [hL']
    have ht' := t.continuous.smul (continuous_const (y := d))
    exact p.test hμ hp hδ hw hJ hU m hm hk (fun k => t k • d) ht'
      (ht'.norm.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)) L
      (F := F) (H := H) hL g
  simpa only [Function.comp_apply, h1, Subgroup.coe_one, mul_one] using eq h 1

end WeylLift.Projection

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  {α : A.ComplexDual} {β : B.ComplexDual}

/-- Compatible inducing embeddings at both ends of a Weyl integral. -/
structure RefinementComparison (w : WeylLift P Q) (W : WeylLift (P.refinement A) (Q.refinement B))
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup)
    (α : A.ComplexDual) (β : B.ComplexDual) where
  a : InducingMap σ τ α
  b : InducingMap (w.act σ) υ β
  ha : Continuous a.atOne
  hb : Continuous b.atOne
  ia : Injective a.j
  ib : Injective b.j
  E : τ.Space ≃L[ℂ] υ.Space
  action : ∀ m v, E.symm ((Q.refinementCoefficient B υ).action m v) =
    (W.act (P.refinementCoefficient A τ)).action m (E.symm v)
  parameter : ∀ x, Q.parabolicRefinementParameter B β (w.parameter x) =
    W.parameter (P.parabolicRefinementParameter A α x)
  eval : ∀ v : smoothVectorsFrechet P.zeroLevi σ.toFrechet,
    ∃ u : smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet,
      u.val = v.val ∧ E ((a.j v).val 1) = (b.j u).val 1

namespace RefinementComparison

variable (c : RefinementComparison w W σ τ υ α β) (x y : P.ComplexDual)

def source : PictureEmbedding σ (P.refinementCoefficient A τ) x
    (P.parabolicRefinementParameter A α x) :=
  c.a.picture c.ha c.ia (ContinuousLinearEquiv.refl ℂ τ.Space) (fun _ _ => rfl) rfl

def target : PictureEmbedding (w.act σ) (W.act (P.refinementCoefficient A τ)) (w.parameter x)
    (W.parameter (P.parabolicRefinementParameter A α x)) :=
  c.b.picture c.hb c.ib c.E.symm c.action (c.parameter x)

theorem source_flat (F : P.normalizedInductionSmooth σ x) :
    (c.source y).lift (flatTransport σ x y F) =
      flatTransport (P.refinementCoefficient A τ) _ _ ((c.source x).lift F) :=
  c.a.picture_flat (δ := P.refinementCoefficient A τ) c.ha c.ia
    (ContinuousLinearEquiv.refl ℂ τ.Space) (fun _ _ => rfl) rfl rfl F

theorem target_flat (F : Q.normalizedInductionSmooth (w.act σ) (w.parameter x)) :
    (c.target y).lift (flatTransport (w.act σ) _ _ F) =
      flatTransport (W.act (P.refinementCoefficient A τ)) _ _ ((c.target x).lift F) :=
  c.b.picture_flat (δ := W.act (P.refinementCoefficient A τ)) c.hb c.ib c.E.symm c.action (c.parameter x) (c.parameter y) F

set_option maxHeartbeats 800000 in
theorem averages (hadm : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (F : P.normalizedInductionSmooth σ x) (H : Q.normalizedInductionSmooth (w.act σ) (w.parameter x))
    (d : τ.Space →L[ℂ] ℂ) (t : C(Q.zeroLevi.maximalCompact, ℂ)) (ht : IsLeftFinite t) :
    ∃ L : σ.Space →L[ℂ] ℂ,
    (∀ g : G, (∫ k : Q.zeroLevi.maximalCompact,
      t k * d (((c.source x).lift F).val (g * (w.levi k.val⁻¹ : G))) ∂Q.zeroLevi.maximalCompactHaar) =
        L (F.val g)) ∧
    (∀ g : G, (∫ k : Q.zeroLevi.maximalCompact,
      t k * d (((c.target x).lift H).val (g * (k.val⁻¹ : G))) ∂Q.zeroLevi.maximalCompactHaar) =
        L (H.val g)) := by
  refine ⟨moment c.b c.E c.hb hadm t ht d, fun g => ?_, fun g => ?_⟩
  · let v := InducingMap.value x g σ F
    obtain ⟨u, hu, _⟩ := c.eval v
    change _ = moment c.b c.E c.hb hadm t ht d v.val
    rw [← hu, moment_apply]
    apply integral_congr_ae
    filter_upwards with k
    change t k * d (c.a.read x (g * (w.levi k.val⁻¹ : G)) F) = _
    rw [c.a.read_mul, ← eval_eq c.b c.E c.a c.eval v u hu, c.E.symm_apply_apply]
  · let u := InducingMap.value (w.parameter x) g (w.act σ) H
    change _ = moment c.b c.E c.hb hadm t ht d u.val
    rw [moment_apply]
    apply integral_congr_ae
    filter_upwards with k
    change t k * d (c.E.symm (c.b.read (w.parameter x) (g * ((k.val⁻¹ : Q.zeroLeviSubgroup) : G)) H)) = _
    rw [c.b.read_mul]

end RefinementComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
