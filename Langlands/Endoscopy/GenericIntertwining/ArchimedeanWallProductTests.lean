import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallOverlap
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! # Continuing the unnormalized scalar product from compact-finite tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open _root_.MeasureTheory Filter Set Function
open scoped _root_.Topology

universe u v b d

private theorem continue_eq {f g : ℂ → ℂ} {a z : ℂ} (hf : MeromorphicOn f univ)
    (hg : MeromorphicOn g univ) (he : ∃ᶠ t in 𝓝[≠] a, f t = g t)
    (hc : ContinuousAt f z) (hd : ContinuousAt g z) : f z = g z := by
  have h₀ := ((hf a (mem_univ _)).frequently_eq_iff_eventuallyEq (hg a (mem_univ _))).mp he
  have ho : meromorphicOrderAt (f - g) a = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (eventuallyEq_iff_sub.mp h₀)
  have h : f =ᶠ[𝓝[≠] z] g := eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <|
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ a) (mem_univ z) ho
  exact tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hd.tendsto.mono_left nhdsWithin_le_nhds) h

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {D : WallSpectrum} {x : P.ComplexDual} {y : Q.ComplexDual} {z : ℂ}

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

/-- Test one order of composition in a single picture. The accumulating
parameters can depend on the compact-finite input and the scalar test. -/
def ProductTests (D : WallSpectrum) (x : P.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))) : Prop :=
  ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, ∀ L : P.normalizedInductionSpace σ x →L[ℂ] ℂ,
    ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, pictureCoefficient x x (fun t => (B t).comp (A t)) F L z =
      (D.density z)⁻¹ * L (P.normalizedInductionEmbed σ x F)

theorem ProductTests.inPicture_eq (h : ProductTests D x A B)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B z)
    (hm : ContinuousAt (fun t => (D.density t)⁻¹) z)
    (F : P.normalizedInductionSmooth σ x) (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    inPicture x x ((B z).comp (A z)) F = (D.density z)⁻¹ • F := by
  have h₁ : Tested x x (fun t => (B t).comp (A t)) (fun f => MeromorphicOn f univ) :=
    Tested.comp_line (y := q z) (fun V _ L t _ => hB _ _ V L t)
      (fun V _ L t _ => hA _ _ V L t) ha
  have h₂ : Tested x x (fun t => (B t).comp (A t)) (fun f => Tendsto f (𝓝 z) (𝓝 (f z))) :=
    Tested.comp_limit (y := q z) (fun V _ L => (hd _ _ V L).tendsto)
      (fun V _ L => (hc _ _ V L).tendsto) ha
  apply embed_injective σ x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_smul, map_smul, smul_eq_mul]
  obtain ⟨a, he⟩ := h F hF L
  exact continue_eq (h₁ F hF L) (g := fun t => (D.density t)⁻¹ * L (P.normalizedInductionEmbed σ x F))
    (fun t _ => (D.density_meromorphic t).inv.mul (MeromorphicAt.const _ t)) he
    (h₂ F hF L) (hm.mul continuousAt_const)

theorem ProductTests.scalar (h : ProductTests D x A B) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B z)
    (hm : ContinuousAt (fun t => (D.density t)⁻¹) z)
    (hu : Continuous (A z)) (hv : Continuous (B z)) :
    ∀ F, B z (A z F) = (D.density z)⁻¹ • F := by
  let := P.continuousSMul_smoothInduction σ (p z)
  let := P.t2Space_smoothInduction σ (p z)
  have hs : Continuous (fun F : P.normalizedInductionSmooth σ (p z) => (D.density z)⁻¹ • F) :=
    continuous_id.const_smul (D.density z)⁻¹
  have he := Continuous.ext_on (P.dense_smoothInduction_kFinite σ (p z) hσ) (hv.comp hu) hs
  refine fun F => congrFun (he ?_) F
  intro V hV
  have hK : flatTransport σ (p z) x V ∈ kFiniteVectors (Ind P σ x) R.maximalCompact :=
    map_mem_kFiniteVectors_of_intertwines_subgroup (flatTransport σ (p z) x).toLinearMap
      R.maximalCompact (flatTransport_ind σ (p z) x) hV
  have ht := h.inPicture_eq ha hA hB hc hd hm _ hK
  simp only [inPicture_apply, flatTransport_trans, flatTransport_self] at ht
  apply (flatTransport σ (p z) x).injective
  rw [map_smul]
  exact ht

theorem ProductTests.plancherel (h : ProductTests D x A B) (h' : ProductTests D y B A)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : CurveRegularity A) (hB : CurveRegularity B)
    (hu : ∀ z, Continuous (A z)) (hv : ∀ z, Continuous (B z)) (a : ℂ) : Plancherel D A B a := by
  have hm : MeromorphicAt (fun t => (D.density t)⁻¹) a := (D.density_meromorphic a).inv
  filter_upwards [hA.2.1 a, hB.2.1 a, hm.eventually_analyticAt] with z hc hd he
  exact ⟨h.scalar hσ hb hA.1 hB.1 hc hd he.continuousAt (hu z) (hv z),
    h'.scalar hτ ha hB.1 hA.1 hd hc he.continuousAt (hv z) (hu z)⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
