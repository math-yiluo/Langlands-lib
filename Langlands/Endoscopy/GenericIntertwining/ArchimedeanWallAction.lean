import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPicture
import Langlands.Representation.RealReductive.InductionMultiplication

/-! # Joint limits for translated sections in a fixed picture -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.LinearLieGroup
open ParabolicPair Filter _root_.Topology MeasureTheory

universe u v b c i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

section Translate

variable (σ) (x ν : P.ComplexDual)

/-- Translation at exponent `ν`, read on the fixed space at `x`. -/
def pictureAction (g : G) : Module.End ℂ (P.normalizedInductionSmooth σ x) :=
  (flatTransport σ ν x).toLinearMap.comp ((Ind P σ ν g).comp (flatTransport σ x ν).toLinearMap)

theorem pictureAction_apply (g : G) (F : P.normalizedInductionSmooth σ x) :
    pictureAction σ x ν g F =
      flatTransport σ ν x (Ind P σ ν g (flatTransport σ x ν F)) := rfl

@[simp] theorem pictureAction_base (g : G) (F : P.normalizedInductionSmooth σ x) :
    pictureAction σ x x g F = Ind P σ x g F := by
  simp only [pictureAction_apply, flatTransport_self]

private def heightMap (P : ParabolicPair R) (g : G) :
    P.ComplexDual →L[ℂ] C(R.maximalCompact, ℂ) := by
  letI : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let L : P.ComplexDual →ₗ[ℂ] C(R.maximalCompact, ℂ) :=
    { toFun := fun η => ⟨fun k => η (P.iwasawaHeight (g⁻¹ * (k : G))), by
        let := moduleNormedRing 𝔸
        let := moduleNormedAlgebra 𝔸
        exact (η : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional.comp
          (P.continuous_iwasawaHeight.comp (continuous_const.mul continuous_subtype_val))⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  exact L.toContinuousLinearMap

local notation "V" => Lp σ.Space 2 R.maximalCompactHaar

private theorem pictureAction_formula (g : G) (F : P.normalizedInductionSmooth σ x) :
    (P.normalizedInductionEmbed σ x (pictureAction σ x ν g F) : V) =
    compactMul σ (NormedSpace.exp (heightMap P g (x - ν)))
      (P.normalizedInductionRep σ x g (P.normalizedInductionEmbed σ x F) : V) := by
  rw [normalizedInductionRep_embed]
  change ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
      (P.normalizedInductionCompactRestriction σ x (pictureAction σ x ν g F)) =
    compactMul σ _ (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
      (P.normalizedInductionCompactRestriction σ x (Ind P σ x g F)))
  rw [compactMul_toLp]
  apply congrArg (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
  ext k
  change (pictureAction σ x ν g F).val k =
    NormedSpace.exp (heightMap P g (x - ν)) k • F.val (g⁻¹ * (k : G))
  rw [pictureAction_apply, flatTransport_compact]
  change (flatTransport σ x ν F).val (g⁻¹ * (k : G)) = _
  rw [flatTransport_apply, Complex.exp_eq_exp_ℂ]
  exact congrArg (fun c : ℂ => c • F.val (g⁻¹ * (k : G)))
    (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ k)
      (continuous_eval_const k) (heightMap P g (x - ν))).symm

set_option maxHeartbeats 800000 in
/-- Both the twist and the input may vary. Convergence is in the fixed Hilbert space. -/
theorem tendsto_pictureAction {ι : Type i} {l : Filter ι} {p : ι → P.ComplexDual}
    (hp : Tendsto p l (𝓝 x)) (g : G)
    {f : ι → P.normalizedInductionSmooth σ x} {F : P.normalizedInductionSmooth σ x}
    (hf : Tendsto (fun z => P.normalizedInductionEmbed σ x (f z)) l
      (𝓝 (P.normalizedInductionEmbed σ x F))) :
    Tendsto (fun z => P.normalizedInductionEmbed σ x (pictureAction σ x (p z) g (f z))) l
      (𝓝 (P.normalizedInductionEmbed σ x (Ind P σ x g F))) := by
  let T : P.ComplexDual × P.normalizedInductionSpace σ x → V := fun t =>
    compactMul σ (NormedSpace.exp (heightMap P g (x - t.1)))
      (P.normalizedInductionRep σ x g t.2 : V)
  have hc : Continuous T :=
    ((compactMul σ).continuous.comp (NormedSpace.exp_continuous.comp
      ((heightMap P g).continuous.comp (continuous_const.sub continuous_fst)))).clm_apply
        (continuous_subtype_val.comp ((P.normalizedInductionRep σ x g).continuous.comp
          continuous_snd))
  have ht := (hc.tendsto (x, P.normalizedInductionEmbed σ x F)).comp (hp.prodMk_nhds hf)
  have he : T (x, P.normalizedInductionEmbed σ x F) =
      (P.normalizedInductionEmbed σ x (Ind P σ x g F) : V) := by
    rw [← pictureAction_base σ x g F]
    exact (pictureAction_formula σ x x g F).symm
  rw [he] at ht
  apply tendsto_subtype_rng.mpr
  exact ht.congr' (Eventually.of_forall fun z => (pictureAction_formula σ x (p z) g (f z)).symm)

end Translate

variable {ι : Type i} {l : Filter ι} {p : ι → P.ComplexDual} {q : ι → Q.ComplexDual}
  {x : P.ComplexDual} {y : Q.ComplexDual}

theorem inPicture_action {ν : P.ComplexDual} {μ : Q.ComplexDual}
    (A : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)) (g : G)
    (F : P.normalizedInductionSmooth σ x) :
    inPicture x y A (pictureAction σ x ν g F) =
      pictureAction τ y μ g (inPicture x y A F) := by
  simp only [pictureAction_apply, inPicture_apply, flatTransport_trans, flatTransport_self,
    A.isIntertwining _ _ g]

/-- Equivariance survives specialization with varying inputs in the compact Hilbert picture. -/
theorem intertwines_of_picture_limit [l.NeBot] (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y))
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (S : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y)
    (h : ∀ (f : ι → P.normalizedInductionSmooth σ x) (F : P.normalizedInductionSmooth σ x),
      Tendsto (fun z => P.normalizedInductionEmbed σ x (f z)) l
        (𝓝 (P.normalizedInductionEmbed σ x F)) →
      Tendsto (fun z => Q.normalizedInductionEmbed τ y (inPicture x y (A z) (f z))) l
        (𝓝 (Q.normalizedInductionEmbed τ y (S F)))) (g : G)
    (F : P.normalizedInductionSmooth σ x) :
    S (Ind P σ x g F) = Ind Q τ y g (S F) := by
  apply embed_injective
  have ha := tendsto_pictureAction σ x hp g (f := fun _ => F) (F := F) tendsto_const_nhds
  have hb := tendsto_pictureAction τ y hq g (h (fun _ => F) F tendsto_const_nhds)
  exact tendsto_nhds_unique_of_eventuallyEq (h _ _ ha) hb
    (Eventually.of_forall fun z => congrArg (Q.normalizedInductionEmbed τ y)
      (inPicture_action (A z) g F))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
