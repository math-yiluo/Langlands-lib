import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDescent

/-! # Products of unnormalized pairs along a complex curve -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall
open Filter _root_.MeasureTheory
open scoped _root_.Topology

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,e} S.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {r : ℂ → S.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {U : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind S δ (r z))}
  {V : ∀ z, (Ind S δ (r z)).IntertwiningMap (Ind Q τ (q z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {s : S.ComplexDual}
  {f g : ℂ → ℂ}

namespace Wall

/-- The reciprocal density in both orders away from isolated parameters,
with meromorphic compact-finite tests in fixed pictures. -/
structure DensityPair (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))) (f : ℂ → ℂ) : Prop where
  forward : CompactCurve x y A
  backward : CompactCurve y x B
  scalar : ∀ t, ∀ᶠ z in 𝓝[≠] t, ProductScalar (A z).toLinearMap (B z).toLinearMap (f z)⁻¹

theorem DensityPair.congr (h : DensityPair x y A B f)
    (he : ∀ t, f =ᶠ[𝓝[≠] t] g) : DensityPair x y A B g := by
  refine ⟨h.forward, h.backward, fun t => ?_⟩
  filter_upwards [he t, h.scalar t] with z hz h'
  rwa [← hz]

theorem DensityPair.symm (h : DensityPair x y A B f) : DensityPair y x B A f := by
  exact ⟨h.backward, h.forward, fun t => (h.scalar t).mono fun _ hz => ⟨hz.2, hz.1⟩⟩

set_option maxHeartbeats 600000 in
theorem DensityPair.comp (hU : DensityPair y s U V g) (hA : DensityPair x y A B f)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    DensityPair x s (fun z => (U z).comp (A z)) (fun z => (B z).comp (V z)) (f * g) := by
  refine ⟨hU.forward.comp hA.forward ha, hA.backward.comp hU.backward ha, fun t => ?_⟩
  filter_upwards [hA.scalar t, hU.scalar t] with z hz hw
  constructor
  · intro F
    change (B z).toLinearMap ((V z).toLinearMap ((U z).toLinearMap ((A z).toLinearMap F))) = _
    rw [hw.1, map_smul, hz.1, smul_smul, Pi.mul_apply, mul_inv_rev]
  · intro F
    change (U z).toLinearMap ((A z).toLinearMap ((B z).toLinearMap ((V z).toLinearMap F))) = _
    rw [hz.2, map_smul, hw.2, smul_smul, Pi.mul_apply, mul_inv]

end Wall

namespace WeylLift

variable {w : WeylLift P Q} [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {J : w.Continuation σ μ} {K : w.inverseLift.Continuation (w.act σ) η}
  {D : WallSpectrum} {H : P.splitPart}

omit [MeasurableSpace w.inverseLift.domain] in
/-- Reindex a curve by a surjective entire function. -/
theorem Continuation.admissible_comp (hp : J.AdmissibleMap p) (hg : Differentiable ℂ g)
    (hs : Function.Surjective g) : J.AdmissibleMap (p ∘ g) := by
  refine ⟨hp.1.comp hg, fun n he => hp.2 n ?_⟩
  funext z
  obtain ⟨t, rfl⟩ := hs z
  exact congrFun he t

/-- Parameterize the same path by a chosen evaluation of the exponents. -/
theorem commonLine_reindex (hf : J.AdmissibleMap p) (hb : K.AdmissibleMap (fun z => w.parameter (p z)))
    (e : ℂ ≃ ℂ) (he : Differentiable ℂ e.symm) (hp : ∀ z, p z H = e z) :
    CommonLine J K H (p ∘ e.symm) := by
  refine ⟨fun z => ?_, Continuation.admissible_comp hf he e.symm.surjective,
    Continuation.admissible_comp hb he e.symm.surjective⟩
  rw [Function.comp_apply, hp, e.apply_symm_apply]

set_option maxHeartbeats 700000 in
theorem LineTests.densityPair {r : ℂ → P.ComplexDual} (h : LineTests J K D H r)
    (hw : w.rep ∈ R.maximalCompact) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hg : Differentiable ℂ g) (hg' : Function.Bijective g) (hp : ∀ z, p z = r (g z))
    (x : P.ComplexDual) (y : Q.ComplexDual) :
    DensityPair x y (fun z => J.value (p z)) (fun z => w.returning (K.value (w.parameter (p z))))
      (D.density ∘ g) := by
  have he : p = r ∘ g := funext hp
  subst p
  refine ⟨(J.curveRegularity hσ (Continuation.admissible_comp h.line.forward hg hg'.2)).compactCurve x y,
    (w.curveRegularity_returning K hσ (p := r ∘ g)
      (Continuation.admissible_comp h.line.backward hg hg'.2)).compactCurve y x, fun t => ?_⟩
  have ht : Tendsto g (𝓝[≠] t) (𝓝[≠] (g t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hg.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hn => mt (@hg'.1 _ _) hn⟩
  exact ht.eventually (h.plancherel hw hσ ha (g t))

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
