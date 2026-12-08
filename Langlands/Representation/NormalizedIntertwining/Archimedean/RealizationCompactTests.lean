import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealizationLaws
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactSeparation
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Finite interpolation of compact tests in smooth Levi realizations -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.Analysis.FiniteSpanIntegral
open Langlands.Geometry.Manifold
open BlockUniformGrowth FiniteVectors Stages

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R

local instance (n : ℕ) : CompactSpace K[n, F] := compactSpace_unitaryMatrices

variable [∀ n, MeasurableSpace K[n, F]] [∀ n, BorelSpace K[n, F]]
  (ν : ∀ i : Fin B.length, Measure K[B.size i, F]) [∀ i, IsFiniteMeasure (ν i)]
  (c : ∀ i : Fin B.length, C(K[B.size i, F], ℂ))

private theorem integrable_test {H : B.Levi F → ℂ} (hH : Continuous H) (p a : B.Levi F) :
    Integrable (fun q => compactProductWeight c q * H (p * unitaryLevi q * a)) (Measure.pi ν) := by
  have hg : Continuous fun q => compactProductWeight c q * H (p * unitaryLevi q * a) :=
    (compactProductWeight c).continuous.mul
      (hH.comp ((continuous_const.mul continuous_unitaryLevi).mul continuous_const))
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The compact test of a realized tensor is linear in that tensor. -/
def leviCompactTestLinear (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ))
    (hE : ∀ u, Continuous (E u)) (p a : B.Levi F) : Module.Dual ℂ (LeviCoefficients π) where
  toFun u := leviCompactTest ν c (E u) p a
  map_add' u v := by
    simp only [leviCompactTest, map_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_test ν c (hE u) p a) (integrable_test ν c (hE v) p a)
  map_smul' z u := by
    simp only [leviCompactTest, RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (compactProductWeight c _), integral_const_mul]

@[simp] theorem leviCompactTestLinear_apply (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ))
    (hE : ∀ u, Continuous (E u)) (p a : B.Levi F) (u : LeviCoefficients π) :
    leviCompactTestLinear ν c E hE p a u = leviCompactTest ν c (E u) p a := rfl

omit [∀ n, MeasurableSpace K[n, F]] [∀ n, BorelSpace K[n, F]] in
private theorem exists_tensorInterpolation (W : Submodule ℂ (LeviCoefficients π))
    [Module.Finite ℂ W] :
    ∃ (r : ℕ) (p : Fin r → B.Levi F) (b : Fin r → LeviCoefficients π),
      ∀ u ∈ W, u = ∑ j, leviTensorMap π u (p j) • b j := by
  obtain ⟨r, p, ℓ, hℓ, hinterp⟩ := Langlands.Analysis.exists_interpolation (W.map (leviTensorMap π))
  have hpre (j : Fin r) : ∃ v ∈ W, leviTensorMap π v = ℓ j := Submodule.mem_map.mp (hℓ j)
  choose b _ hb using hpre
  refine ⟨r, p, b, fun u hu => leviTensorMap_injective π (funext fun m => ?_)⟩
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] using
    hinterp (leviTensorMap π u) (Submodule.mem_map_of_mem hu) m

omit [∀ n, MeasurableSpace K[n, F]] [∀ n, BorelSpace K[n, F]] in
private theorem tprod_mem_mapIncl_range (U : ∀ i, Submodule ℂ (π i).KFinite)
    (v : ∀ i, (π i).KFinite) (hv : ∀ i, v i ∈ U i) :
    PiTensorProduct.tprod ℂ v ∈ LinearMap.range (PiTensorProduct.mapIncl U) := by
  refine ⟨PiTensorProduct.tprod ℂ (fun i => (⟨v i, hv i⟩ : U i)), ?_⟩
  simp only [PiTensorProduct.mapIncl, PiTensorProduct.map_tprod, Submodule.subtype_apply]

private def blockAverage (i : Fin B.length) (v : (π i).KFinite) : (π i).KFinite :=
  algebraicCompactAverage (π i).gkRep (fun u => kFiniteRep_isFiniteVector _ _ u)
    (fun u l => kFiniteRep_continuous (π i).space (π i).smooth _ u l) (ν i) (c i) v

private theorem eval_blockAverage (i : Fin B.length) (v : (π i).KFinite)
    (m : GL (B.size i) F) :
    blockEval (π i) m (blockAverage ν c i v) =
      ∫ q, c i q * blockEval (π i) m ((π i).gkRep q v) ∂(ν i) :=
  dual_algebraicCompactAverage (π i).gkRep _ _ (ν i) (c i) v (blockEval (π i) m)

omit [∀ n, MeasurableSpace K[n, F]] [∀ n, BorelSpace K[n, F]] in
private theorem hasFiniteContinuousSpan_tensorOrbit (v : ∀ i, (π i).KFinite) :
    HasFiniteContinuousSpan (fun q : LeviUnitary F B =>
      compactProductWeight c q • PiTensorProduct.tprod ℂ (fun i => (π i).gkRep (q i) (v i))) := by
  let w (q : LeviUnitary F B) : LeviCoefficients π :=
    compactProductWeight c q • PiTensorProduct.tprod ℂ (fun i => (π i).gkRep (q i) (v i))
  let U (i : Fin B.length) := orbitSpan (π i).gkRep (v i)
  let (i : Fin B.length) : Module.Finite ℂ (U i) := kFiniteRep_isFiniteVector _ _ (v i)
  let W := LinearMap.range (PiTensorProduct.mapIncl U)
  let : Module.Finite ℂ W := inferInstanceAs
    (Module.Finite ℂ (LinearMap.range (PiTensorProduct.mapIncl U)))
  have hw (q : LeviUnitary F B) : w q ∈ W := W.smul_mem _
    (tprod_mem_mapIncl_range U _ (fun i => action_mem_orbitSpan _ _ _))
  have hW : W.FG := Module.Finite.iff_fg.mp inferInstance
  have hle : Submodule.span ℂ (Set.range w) ≤ W := Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hw)
  refine ⟨?_, fun ℓ => ?_⟩
  · exact Submodule.FG.of_le (R := ℂ) (M := LeviCoefficients π) (T := W) hW hle
  obtain ⟨r, p, b, hb⟩ := exists_tensorInterpolation W
  have hcoeff : (fun q => ℓ (w q)) = fun q => ∑ j, leviTensorMap π (w q) (p j) * ℓ (b j) := by
    funext q
    have h := congrArg ℓ (hb (w q) (hw q))
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hcont (m : B.Levi F) : Continuous fun q => leviTensorMap π (w q) m := by
    simp only [w, map_smul, Pi.smul_apply, smul_eq_mul, ← PiTensorProduct.map_tprod,
      leviTensorMap_compact]
    exact (compactProductWeight c).continuous.mul
      ((isLeviSmooth_leviTensorMap π _).continuous.comp
        (continuous_const.mul continuous_unitaryLevi))
  rw [hcoeff]
  exact continuous_finsetSum _ fun j _ => (hcont (p j)).mul continuous_const

private theorem tensorCompactAverage_eq (v : ∀ i, (π i).KFinite) :
    integral (Measure.pi ν)
      (fun q : LeviUnitary F B => compactProductWeight c q •
        PiTensorProduct.tprod ℂ (fun i => (π i).gkRep (q i) (v i)))
      (hasFiniteContinuousSpan_tensorOrbit c v) =
    PiTensorProduct.tprod ℂ (fun i => blockAverage ν c i (v i)) := by
  apply leviTensorMap_injective π
  funext m
  let ℓ : Module.Dual ℂ (LeviCoefficients π) := (LinearMap.proj m).comp (leviTensorMap π)
  change ℓ _ = ℓ _
  have hInt := Analysis.FiniteSpanIntegral.dual_integral (Measure.pi ν) _
    (hasFiniteContinuousSpan_tensorOrbit c v) ℓ
  refine hInt.trans ?_
  have h (u : ∀ i, (π i).KFinite) : ℓ (PiTensorProduct.tprod ℂ u) =
      ∏ i, blockEval (π i) (m i) (u i) := by
    change leviTensorMap π (PiTensorProduct.tprod ℂ u) m = _
    rw [leviTensorMap_tprod]
    rfl
  simp only [map_smul, smul_eq_mul, h, eval_blockAverage]
  simp_rw [compactProductWeight, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod
    (fun i q => c i q * blockEval (π i) (m i) ((π i).gkRep q (v i))) (μ := ν)

private theorem leviCompactTest_unitary_tprod
    (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (hE : IsLeviRealization E)
    (v : ∀ i, (π i).KFinite) (m : B.Levi F) (q₀ : LeviUnitary F B) :
    leviCompactTest ν c (E (PiTensorProduct.tprod ℂ v)) m (unitaryLevi q₀) =
      E (PiTensorProduct.tprod ℂ (fun i => blockAverage ν c i ((π i).gkRep (q₀ i) (v i)))) m := by
  let u (i : Fin B.length) := (π i).gkRep (q₀ i) (v i)
  let ℓ : Module.Dual ℂ (LeviCoefficients π) := (LinearMap.proj m).comp E
  change (∫ q, compactProductWeight c q *
    E (PiTensorProduct.tprod ℂ v) (m * unitaryLevi q * unitaryLevi q₀) ∂(Measure.pi ν)) =
    ℓ (PiTensorProduct.tprod ℂ (fun i => blockAverage ν c i (u i)))
  rw [← tensorCompactAverage_eq ν c u]
  have hInt := Analysis.FiniteSpanIntegral.dual_integral (Measure.pi ν) _
    (hasFiniteContinuousSpan_tensorOrbit c u) ℓ
  refine Eq.trans ?_ hInt.symm
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    change compactProductWeight c q * E (PiTensorProduct.tprod ℂ v)
      ((m * fun i => Unitary.toUnits (q i)) * fun i => Unitary.toUnits (q₀ i)) = _
    rw [← hE.2.1 q₀, ← hE.2.1 q, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    exact (ℓ.map_smul (compactProductWeight c q) _).symm

private def blockCompactTestLinear
    (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (hE : IsLeviRealization E)
    (p a : B.Levi F) (v : ∀ i, (π i).KFinite) (i : Fin B.length) :
    (π i).KFinite →ₗ[ℂ] (GL (B.size i) F → ℂ) :=
  (LinearMap.pi fun z => leviCompactTestLinear ν c E
    (fun u => (hE.1 u).continuous) p (Function.update a i z)).comp
      ((PiTensorProduct.tprod ℂ).toLinearMap v i)

private theorem blockCompactTestLinear_smooth
    (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (hE : IsLeviRealization E)
    (p a : B.Levi F) (v : ∀ i, (π i).KFinite) (i : Fin B.length) :
    (∀ u, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞
      (blockCompactTestLinear ν c E hE p a v i u)) ∧
    ∀ X u, blockCompactTestLinear ν c E hE p a v i (blockDerivative (π i) X u) =
      rightDerivative (matrixModel F (B.size i)) X (blockCompactTestLinear ν c E hE p a v i u) := by
  let T := (PiTensorProduct.tprod ℂ).toLinearMap v i
  let Φ (u : (π i).KFinite) (q : LeviUnitary F B) (z : GL (B.size i) F) :=
    compactProductWeight c q * E (T u) (p * unitaryLevi q * Function.update a i z)
  have hleft (u : (π i).KFinite) (q : LeviUnitary F B) :
      (fun z => E (T u) (p * unitaryLevi q * Function.update a i z)) =
        fun z => E (T u) (Function.update (p * unitaryLevi q * a) i
          ((p * unitaryLevi q) i * z)) := by
    funext z
    apply congrArg (E (T u))
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  have hs (u : (π i).KFinite) (q : LeviUnitary F B) :
      ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞
        (fun z => E (T u) (p * unitaryLevi q * Function.update a i z)) := by
    rw [hleft]
    exact ((hE.1 (T u)).contMDiff_update _ i).comp contMDiff_mul_left
  have hjoint (u : (π i).KFinite) :
      Continuous fun x : GL (B.size i) F × LeviUnitary F B => Φ u x.2 x.1 := by
    have hup : Continuous fun x : GL (B.size i) F × LeviUnitary F B =>
        Function.update a i x.1 := by
      apply continuous_pi
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa only [Function.update_self] using continuous_fst
      · simp only [Function.update_of_ne hj]
        exact continuous_const
    exact ((compactProductWeight c).continuous.comp continuous_snd).mul
      ((hE.1 (T u)).continuous.comp
        ((continuous_const.mul (continuous_unitaryLevi.comp continuous_snd)).mul hup))
  have h := contMDiff_integral_of_dominated_invariantDerivatives
    (E := Matrix (Fin (B.size i)) (Fin (B.size i)) F) (G := GL (B.size i) F)
    (μ := Measure.pi ν) (f := Φ) (fun X u => blockDerivative (π i) X u)
    (fun u q => smooth_const_mul _ (hs u q))
    (fun u q X => by
      change Matrix (Fin (B.size i)) (Fin (B.size i)) F at X
      change rightDerivative (matrixModel F (B.size i)) X
        (compactProductWeight c q • (fun z => E (T u)
          (p * unitaryLevi q * Function.update a i z))) = Φ (blockDerivative (π i) X u) q
      rw [rightDerivative_smul (hs u q), hleft]
      funext z
      change compactProductWeight c q * groupDirectionalValue (matrixModel F (B.size i)) X
        (fun b => E (T u) (Function.update (p * unitaryLevi q * a) i
          ((p * unitaryLevi q) i * b))) z = _
      rw [groupDirectionalValue_leftTranslation (matrixModel F (B.size i)) X
        ((p * unitaryLevi q) i) (fun b => E (T u) (Function.update (p * unitaryLevi q * a) i b))]
      let m := p * unitaryLevi q * Function.update a i z
      have hm : Function.update (p * unitaryLevi q * a) i = Function.update m i := by
        funext b j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [m, Function.update_of_ne hj]
      rw [hm]
      have hm' : (p * unitaryLevi q) i * z = m i := by simp [m]
      rw [hm']
      apply congrArg (fun y : ℂ => compactProductWeight c q * y)
      change rightDerivative (matrixModel F (B.size i)) X
        (fun b => E (T u) (Function.update m i b)) (m i) =
          E (T (blockDerivative (π i) X u)) m
      simpa only [T, MultilinearMap.toLinearMap_apply, Function.update_self, Function.update_idem] using
        (hE.2.2 i X (Function.update v i u) m).symm)
    (fun u z => (integrable_test ν c (hE.1 (T u)).continuous p
      (Function.update a i z)).aestronglyMeasurable)
    (fun u z => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (((hjoint u).comp (Continuous.prodMk_right z)).continuousOn)
      refine ⟨_, isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun b q => ‖Φ u q b‖ < C + 1) (fun q _ => ?_), fun _ => C + 1,
        integrable_const _, fun q b hb => (hb q (mem_univ q)).le⟩
      exact ((continuous_norm.comp (hjoint u)).continuousAt.eventually_lt continuousAt_const
        ((hC q (mem_univ q)).trans_lt (lt_add_one C))))
  exact ⟨h.1, fun X u => (h.2 u X).symm⟩

omit [∀ n, MeasurableSpace K[n, F]] [∀ n, BorelSpace K[n, F]] in
private theorem monic_blockLaplacian_of_admissible {n : ℕ} (β : Block F n)
    (hadm : IsAdmissibleGKModule β.gkRep) (f : β.KFinite) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (blockLaplacian β) p f = 0 := by
  obtain ⟨U, hU, hfU, hTU⟩ := exists_finiteDimensional_stable_of_admissible β.gkRep hadm
    (fun v => kFiniteRep_isFiniteVector _ _ v) (fun v ℓ => kFiniteRep_continuous β.space β.smooth _ v ℓ)
    (blockLaplacian β) (blockLaplacian_comm β) f
  let : FiniteDimensional ℂ U := hU
  exact Langlands.Automorphic.UniformGrowthReduction.exists_monic_aeval_eq_zero _ U hTU f hfU

variable [∀ i, (ν i).IsMulLeftInvariant]

set_option maxHeartbeats 600000 in
/-- Compact tests in a smooth realization factor through finitely many compact tests
in the product realization. Admissibility bounds the range of the block averages. -/
theorem exists_leviCompactTest_expansion
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    (hc : ∀ i, IsFiniteVector leftRegular (c i)) :
    ∃ (r : ℕ) (p : Fin r → B.Levi F) (b : Fin r → LeviCoefficients π),
      ∀ (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)), IsLeviRealization E →
        ∀ v m a, leviCompactTest ν c (E v) m a =
          ∑ j, E (b j) m * leviCompactTest ν c (leviTensorMap π v) (p j) a := by
  have hA (i : Fin B.length) : ∃ U : Submodule ℂ (π i).KFinite, FiniteDimensional ℂ U ∧
      ∀ v, blockAverage ν c i v ∈ U :=
    exists_finiteDimensional_algebraicCompactAverage (π i).gkRep
      (fun v => kFiniteRep_isFiniteVector _ _ v)
      (fun v ℓ => kFiniteRep_continuous (π i).space (π i).smooth _ v ℓ)
      (ν i) (hadm i) (c i) (hc i)
  choose U hU hmem using hA
  let (i : Fin B.length) : Module.Finite ℂ (U i) := hU i
  obtain ⟨r, p, b, hb⟩ := exists_tensorInterpolation (LinearMap.range (PiTensorProduct.mapIncl U))
  refine ⟨r, p, b, fun E hE v m a => ?_⟩
  let I := leviTensorMap π
  have hI : IsLeviRealization I := isLeviRealization_leviTensorMap π
  let H (a : B.Levi F) : Module.Dual ℂ (LeviCoefficients π) :=
    leviCompactTestLinear ν c E (fun u => (hE.1 u).continuous) m a
  let J (a : B.Levi F) : Module.Dual ℂ (LeviCoefficients π) :=
    ∑ j, E (b j) m • leviCompactTestLinear ν c I (fun u => (hI.1 u).continuous) (p j) a
  have hunitary (v : ∀ i, (π i).KFinite) (q : LeviUnitary F B) :
      H (unitaryLevi q) (PiTensorProduct.tprod ℂ v) =
        J (unitaryLevi q) (PiTensorProduct.tprod ℂ v) := by
    let u (i : Fin B.length) := blockAverage ν c i ((π i).gkRep (q i) (v i))
    have hu := tprod_mem_mapIncl_range U u (fun i => hmem i _)
    have he := congrArg (fun z => E z m) (hb _ hu)
    simp only [H, J, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leviCompactTestLinear_apply]
    rw [leviCompactTest_unitary_tprod ν c E hE]
    simp_rw [leviCompactTest_unitary_tprod ν c I hI]
    change E (PiTensorProduct.tprod ℂ u) m = ∑ j, E (b j) m * I (PiTensorProduct.tprod ℂ u) (p j)
    change E (PiTensorProduct.tprod ℂ u) m = E (∑ j, I (PiTensorProduct.tprod ℂ u) (p j) • b j) m at he
    rw [he]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hall (S : Finset (Fin B.length)) (a : B.Levi F)
      (ha : ∀ i ∉ S, ∃ q : K[B.size i, F], Unitary.toUnits q = a i)
      (v : ∀ i, (π i).KFinite) : H a (PiTensorProduct.tprod ℂ v) = J a (PiTensorProduct.tprod ℂ v) := by
    induction S using Finset.induction_on generalizing a v with
    | empty =>
      choose q hq using fun i => ha i (Finset.notMem_empty i)
      have hea : unitaryLevi q = a := funext hq
      rw [← hea]
      exact hunitary v q
    | insert i S hi ih =>
      let H₁ := blockCompactTestLinear ν c E hE m a v i
      let W (j : Fin r) := blockCompactTestLinear ν c I hI (p j) a v i
      let H₂ : (π i).KFinite →ₗ[ℂ] (GL (B.size i) F → ℂ) := ∑ j, E (b j) m • W j
      have h₁ := blockCompactTestLinear_smooth ν c E hE m a v i
      have hW (j : Fin r) := blockCompactTestLinear_smooth ν c I hI (p j) a v i
      have hterms (u : (π i).KFinite) (j : Fin r) :
          ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (E (b j) m • W j u) :=
        smooth_const_mul _ ((hW j).1 u)
      have h₂s (u : (π i).KFinite) : ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (H₂ u) := by
        simpa only [H₂, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_apply] using
          contMDiff_finsetSum (t := Finset.univ) fun j _ => hterms u j
      have h₂D (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) (u : (π i).KFinite) :
          H₂ (blockDerivative (π i) X u) =
            rightDerivative (matrixModel F (B.size i)) X (H₂ u) := by
        simp only [H₂, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [rightDerivative_finsetSum Finset.univ _ (hterms u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [rightDerivative_smul ((hW j).1 u), ← (hW j).2 X u]
      have hk (u : (π i).KFinite) (k : GL (B.size i) F) (hk : k ∈ unitaryCompact F (B.size i)) :
          H₁ u k = H₂ u k := by
        have hu (j : Fin B.length) (hj : j ∉ S) :
            ∃ q : K[B.size j, F], Unitary.toUnits q = Function.update a i k j := by
          rcases eq_or_ne j i with rfl | hji
          · exact ⟨compactToUnitary ⟨k, hk⟩, by simpa using toUnits_compactToUnitary ⟨k, hk⟩⟩
          · simpa only [Function.update_of_ne hji] using
              ha j (by simp [hji, hj])
        simpa only [H₁, H₂, W, blockCompactTestLinear, LinearMap.comp_apply, LinearMap.pi_apply,
          MultilinearMap.toLinearMap_apply, H, J, LinearMap.sum_apply, LinearMap.smul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          ih (Function.update a i k) hu (Function.update v i u)
      have he : H₁ = H₂ := eq_of_unitaryEval_of_blockLaplacian (blockDerivative (π i))
        h₁.1 h₂s h₁.2 h₂D (monic_blockLaplacian_of_admissible (π i) (hadm i)) hk
      have h := congrFun (LinearMap.congr_fun he (v i)) (a i)
      simpa only [H₁, H₂, W, blockCompactTestLinear, LinearMap.comp_apply, LinearMap.pi_apply,
        MultilinearMap.toLinearMap_apply, Function.update_eq_self, H, J, LinearMap.sum_apply,
        LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have he : H a = J a := PiTensorProduct.ext (MultilinearMap.ext
    (fun u => hall Finset.univ a (fun i hi => (hi (Finset.mem_univ i)).elim) u))
  simpa only [H, J, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leviCompactTestLinear_apply]
    using LinearMap.congr_fun he v

end Langlands.NormalizedIntertwining.Archimedean
