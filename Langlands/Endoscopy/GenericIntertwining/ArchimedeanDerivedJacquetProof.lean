import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDerivedJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetExpansionProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetDensityContinuationProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentGenerationProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetIntegrationProof

/-! # Entire Jacquet integrals from convergence for derived Whittaker forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module
open scoped _root_.Topology

universe u v b

section

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {R : RealReductiveGroup 𝔸 G} {B P : ParabolicPair R} {U : Subgroup G}
  {c : JacquetCell U} {χ : U →* ℂˣ} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {t : ℝ}

private theorem density_of_expansion (hc : GenericCell B P c χ) (hu : σ.IsUnitary)
    (hw : SmoothWhittaker c χ σ ω)
    (hi : ∀ y ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (integrand c χ ω F) c.μ)
    {T : ∀ y : P.ComplexDual, P.normalizedInductionSmooth σ y → ℂ}
    (hT : T ∈ jacquetExpansions c χ ω) {j : ℕ} (L : ShiftedDual σ t j)
    (he : ∀ x F, L x F = T (x.val + P.determinantShift j) F) :
    HasJacquetDensity c χ ω L := by
  let V := smoothVectorsFrechet P.zeroLevi σ.toFrechet
  let D := Submodule.span ℂ (Set.range fun w : List P.zeroLevi.lieAlgebra =>
    ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w))
  let A := Submodule.span ℂ {f : P.ComplexDual → Dual ℂ σ.Space |
    ∃ (a : P.ComplexDual → ℂ) (η : Dual ℂ σ.Space),
      Differentiable ℂ a ∧ f = fun y => a y • η}
  have hb := jacquetWordBounds P c χ σ ω t hc.opposite hu hw hi
  suffices ∃ K : P.ComplexDual → c.domain → Dual ℂ σ.Space,
      (fun y => K y 1) ∈ A ∧ ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
      (∀ v ∈ V, Continuous fun n => K y n v) ∧ (K y 1).comp V.subtype ∈ D ∧
      ∀ F : P.normalizedInductionSmooth σ y,
        let k := fun n : c.domain => integrand c χ (K y n) F n
        Integrable k c.μ ∧ T y F = ∫ n, k n ∂c.μ by
    obtain ⟨K,hK,r,hr⟩ := this
    obtain ⟨s,hs⟩ := exists_cone_sub (-P.determinantShift j) r
    refine ⟨K,hK,s,fun x hx => ?_⟩
    have hy := hs _ hx
    rw [sub_neg_eq_add] at hy
    obtain ⟨hcont,hmem,hF⟩ := hr _ hy
    exact ⟨hcont,hb.1 _ hmem,hmem,fun F => ⟨(hF F).1,(he x F).trans (hF F).2⟩⟩
  clear he L
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨w,η,a,f,r,hη,ha,hf,hT⟩ := h
    obtain ⟨s,hs⟩ := (hb.2 w η hη).2 f hf
    let g := fun n : c.domain => n.val⁻¹ * c.long
    let K := fun (y : P.ComplexDual) (n : c.domain) => (a y * f (g n)) • η
    refine ⟨K,Submodule.subset_span ⟨fun y => a y * f (g 1),η,
      ha.mul (differentiable_const _),rfl⟩,max r s,fun y hy => ?_⟩
    refine ⟨?_,?_,fun F => ?_⟩
    · intro v _
      have hg : Continuous g := continuous_subtype_val.inv.mul continuous_const
      exact (continuous_const.mul ((R.continuous_of_mem_adCoeffAlgebra hf).comp hg)).mul
        continuous_const
    · have hmem : η.comp V.subtype ∈ D := by
        rw [hη]
        exact Submodule.subset_span ⟨w,rfl⟩
      exact D.smul_mem (a y * f (g 1)) hmem
    · have eq : (fun n : c.domain => integrand c χ (K y n) F n) =
          fun n : c.domain => a y * (f (g n) * integrand c χ η F n) := by
        funext n
        simp only [K, integrand, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
      dsimp only
      rw [eq, integral_const_mul, hT y (fun α hα H hH =>
        (le_max_left r s).trans_lt (hy α hα H hH))]
      exact ⟨(hs y (fun α hα H hH => (le_max_right r s).trans_lt (hy α hα H hH)) F).const_mul _,rfl⟩
  | zero =>
    refine ⟨0,A.zero_mem,0,fun y _ => ⟨fun _ _ => continuous_const,D.zero_mem,fun F => ?_⟩⟩
    simp [integrand]
  | add T S _ _ hT hS =>
    obtain ⟨K,hK,r,hr⟩ := hT
    obtain ⟨M,hM,s,hs⟩ := hS
    refine ⟨K + M,A.add_mem hK hM,max r s,fun y hy => ?_⟩
    obtain ⟨hk,hk',hkF⟩ := hr y fun α hα H hH => (le_max_left r s).trans_lt (hy α hα H hH)
    obtain ⟨hm,hm',hmF⟩ := hs y fun α hα H hH => (le_max_right r s).trans_lt (hy α hα H hH)
    refine ⟨fun v hv => (hk v hv).add (hm v hv),D.add_mem hk' hm',fun F => ?_⟩
    have eq : (fun n : c.domain => integrand c χ ((K + M) y n) F n) =
        fun n : c.domain => integrand c χ (K y n) F n + integrand c χ (M y n) F n := by
      funext n
      simp only [Pi.add_apply, integrand, LinearMap.add_apply, add_mul]
    dsimp only
    rw [eq, integral_add (hkF F).1 (hmF F).1, Pi.add_apply, Pi.add_apply, (hkF F).2, (hmF F).2]
    exact ⟨(hkF F).1.add (hmF F).1,rfl⟩
  | smul z T _ hT =>
    obtain ⟨K,hK,r,hr⟩ := hT
    refine ⟨z • K,A.smul_mem z hK,r,fun y hy => ?_⟩
    obtain ⟨hk,hk',hkF⟩ := hr y hy
    refine ⟨fun v hv => continuous_const.mul (hk v hv),D.smul_mem z hk',fun F => ?_⟩
    have eq : (fun n : c.domain => integrand c χ ((z • K) y n) F n) =
        fun n : c.domain => z * integrand c χ (K y n) F n := by
      funext n
      simp only [Pi.smul_apply, integrand, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    dsimp only
    rw [eq, integral_const_mul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, (hkF F).2]
    exact ⟨(hkF F).1.const_mul z,rfl⟩

end

theorem derivedJacquetContinuation : DerivedJacquetContinuation.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω t hc hu hw ht
  have hi := ht ω hw (Submodule.subset_span ⟨[],rfl⟩)
  obtain ⟨d,hd⟩ := jacquetGradingIntegration B P c χ hc
  apply jacquetMomentGeneration B P c χ σ ω d t t hc hu hw hi
  intro j
  let y := fun x : P.positiveConeTranslate t => x.val + P.determinantShift j
  let E := jacquetExpansions c χ ω
  let W : Submodule ℂ (ShiftedDual σ t j) :=
    { carrier := {L | (∀ x, Continuous[P.smoothInductionTopology σ (y x), inferInstance] (L x)) ∧
        ∃ T ∈ E, ∀ x F, L x F = T (y x) F}
      zero_mem' := by
        refine ⟨?_,0,E.zero_mem,fun _ _ => rfl⟩
        intro x
        let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (y x)) :=
          P.smoothInductionTopology σ (y x)
        exact continuous_const
      add_mem' := by
        rintro L M ⟨hL,T,hT,eT⟩ ⟨hM,S,hS,eS⟩
        refine ⟨?_,T + S,E.add_mem hT hS,fun x F => congrArg₂ (· + ·) (eT x F) (eS x F)⟩
        intro x
        let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (y x)) :=
          P.smoothInductionTopology σ (y x)
        exact (hL x).add (hM x)
      smul_mem' := by
        rintro z L ⟨hL,T,hT,eT⟩
        refine ⟨?_,z • T,E.smul_mem z hT,fun x F => congrArg (z * ·) (eT x F)⟩
        intro x
        let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (y x)) :=
          P.smoothInductionTopology σ (y x)
        exact continuous_const.mul (hL x) }
  refine ⟨W,?_,?_,?_⟩
  · intro e
    let J (x : P.positiveConeTranslate t) := integralFunctional jacquetIntegralWhittaker hc hw
      x.val (hi _ x.property)
    let L : ShiftedDual σ t j := fun x => (J x).val.comp (momentMul σ x.val e)
    let T (z : P.ComplexDual) (F : P.normalizedInductionSmooth σ z) :=
      ∫ n : c.domain, e.val (n.val⁻¹ * c.long) * integrand c χ ω F n ∂c.μ
    have hT : T ∈ E := by
      refine Submodule.subset_span ⟨[],ω,fun _ => 1,e.val,0,rfl,differentiable_const _,
        P.nilradicalCoeffSpace_le_adCoeffAlgebra j e.property,fun z _ F => ?_⟩
      exact (one_mul _).symm
    have he (x) (F) : L x F = T (y x) F := by
      change (∫ n, integrand c χ ω (momentMul σ x.val e F) n ∂c.μ) = _
      unfold T
      apply integral_congr_ae
      filter_upwards with n
      simp only [integrand, momentMul_apply, map_smul, smul_eq_mul, mul_assoc]
    refine ⟨L,⟨?_,T,hT,he⟩,he⟩
    intro x
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x.val) :=
      P.smoothInductionTopology σ x.val
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (y x)) :=
      P.smoothInductionTopology σ (y x)
    have hJ := continuous_of_integral hu hw (J x) (fun F => ⟨hi _ x.property F,rfl⟩)
    exact hJ.comp (continuous_momentMul σ x.val hu e)
  · rintro Z L ⟨hL,T,hT,eT⟩
    refine ⟨?_,_,jacquetExpansionStability B P c χ σ ω t hc hu hw hi T hT Z,
      fun x F => eT x (indDerivative σ (y x) Z F)⟩
    intro x
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (y x)) :=
      P.smoothInductionTopology σ (y x)
    exact (hL x).comp (continuous_indDerivative σ (y x) Z)
  · rintro L ⟨hL,T,hT,eT⟩ hψ
    exact jacquetDensityContinuation B P c χ σ ω t t j L hc ht
      (density_of_expansion hc hu hw hi hT L eT)
      (fun x => hd σ (y x) (L x) hu (hL x) (fun i => hψ i x))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
