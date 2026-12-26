import Langlands.Stabilization.Spectral.AdelicCharacterIndependence
import Langlands.Stabilization.Spectral.FiniteRankSeparationProof

/-! # Independence by convolution and finite-rank interpolation -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints Automorphic.GroupSchemeFunctions

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G}

local notation "A" => AdelicGroupPoints F G

/-- Product in the ordinary group coordinate. -/
def AdelicTwist.Test.convolution (h k : D.Test) : D.Test :=
  ⟨Hecke.convolutionIntegral Measure.haar h.val k.val,
    isAdelicTestFunction_convolutionIntegral D.smooth h.property.1 k.property.1,
    isInfiniteSubgroupFiniteFunction_convolutionIntegral D.K h.property.1.1.1
      k.property.1.1.1 k.property.1.2.1 k.property.2.1,
    isInfiniteSubgroupFiniteFunction_convolutionIntegral_inv D.K h.property.1.1.1
      h.property.1.2.1 k.property.1.1.1 h.property.2.2⟩

namespace AdelicOmegaRep

variable (π : AdelicOmegaRep.{u,v} D)

theorem integrated_pair (h : D.Test) (v : π.V) (l : π.V →L[ℂ] ℂ) :
    l (π.integrated h v) = ∫ x : A, h.val x * l (π.rho x v) ∂Measure.haar :=
  (π.integrals h).choose_spec.2 v l

/-- Pair the two integrations against a continuous linear form and use
right convolution on the associated continuous matrix coefficient. -/
theorem integrated_convolution (h k : D.Test) (v : π.V) :
    π.integrated (h.convolution k) v = π.integrated h (π.integrated k v) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  let f : A → ℂ := fun g => l (π.rho g v)
  have hf : Continuous f := l.continuous.comp
    (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  have hconv := rightConvolution_convolutionIntegral
    h.property.1.1.1 h.property.1.2.1 k.property.1.1.1 k.property.1.2.1 hf 1
  rw [π.integrated_pair, π.integrated_pair]
  simp only [rightConvolution, one_mul, f] at hconv
  refine hconv.trans ?_
  congr 1 with g
  rw [show l (π.rho g (π.integrated k v)) = _ from π.integrated_pair k v (l.comp (π.rho g))]
  simp only [map_mul, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]

private theorem nonzero_integral (hπ : π.IsIrreducible) :
    ∃ h : D.Test, ∃ v : π.V, π.integrated h v ≠ 0 := by
  have : IsSimpleModule D.TestAlgebra π.core := hπ.2
  have : Nontrivial π.core := IsSimpleModule.nontrivial D.TestAlgebra π.core
  by_contra! heq
  apply (Submodule.nontrivial_iff_ne_bot.mp this)
  refine le_bot_iff.mp (iSup_le fun h => ?_)
  rintro _ ⟨x, rfl⟩
  exact heq h x

private theorem nonzero_on_core (hπ : π.IsIrreducible) (T : π.V →L[ℂ] π.V)
    {v : π.V} (hv : T v ≠ 0) : ∃ x : π.core, T x ≠ 0 := by
  by_contra! heq
  have hz : Set.EqOn T (fun _ => 0) (π.core : Set π.V) := fun x hx => heq ⟨x, hx⟩
  exact hv (hz.closure T.continuous continuous_const (hπ.1 v))

private theorem exists_twistedOperator_ne_zero (hπ : π.IsIrreducible) :
    ∃ h : D.Test, π.twistedOperator h ≠ 0 := by
  obtain ⟨h, v, hv⟩ := π.nonzero_integral hπ
  obtain ⟨x, hx⟩ := π.nonzero_on_core hπ ((π.integrated h).comp π.twist.toContinuousLinearMap)
    (v := π.twist.symm v) (by simpa using hv)
  refine ⟨h, fun hz => hx ?_⟩
  exact congrArg (fun T : finiteRankEnd π.core => (T.val x).val) hz

private theorem exists_action (hπ : π.IsIrreducible) :
    ∃ b : D.TestAlgebra, DistribSMul.toLinearMap ℂ π.core b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ π.core b ∈ finiteRankEnd π.core := by
  obtain ⟨h, v, hv⟩ := π.nonzero_integral hπ
  obtain ⟨x, hx⟩ := π.nonzero_on_core hπ (π.integrated h) hv
  refine ⟨FreeAlgebra.ι ℂ h, ?_⟩
  change π.action (FreeAlgebra.ι ℂ h) ≠ 0 ∧ π.action (FreeAlgebra.ι ℂ h) ∈ _
  rw [action, FreeAlgebra.lift_ι_apply]
  refine ⟨fun hz => hx ?_, ?_⟩
  · exact congrArg (fun T : Module.End ℂ π.core => (T x).val) hz
  · have : IsNoetherian ℂ (π.integrated h).toLinearMap.range := (π.integrals h).choose_spec.1
    have hfin : (π.intoCore h).HasNoetherianRange :=
      LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
    exact hfin.comp_right _

/-- Trace after multiplication on the left by a word of ordinary tests. -/
private def testTrace (k : D.Test) : D.TestAlgebra →ₗ[ℂ] ℂ where
  toFun a := translatedTrace (π.twistedOperator k) a
  map_add' a b := by
    unfold translatedTrace
    rw [← map_add]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact add_smul a b ((π.twistedOperator k).val x)
  map_smul' c a := by
    unfold translatedTrace
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact smul_assoc c a ((π.twistedOperator k).val x)

private theorem testTrace_one (k : D.Test) : π.testTrace k 1 = π.character k := by
  change translatedTrace (π.twistedOperator k) (1 : D.TestAlgebra) = _
  unfold translatedTrace character
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  exact LinearMap.ext fun x => one_smul D.TestAlgebra ((π.twistedOperator k).val x)

private theorem testTrace_mul_generator (a : D.TestAlgebra) (h k : D.Test) :
    π.testTrace k (a * FreeAlgebra.ι ℂ h) = π.testTrace (h.convolution k) a := by
  change translatedTrace (π.twistedOperator k) (a * FreeAlgebra.ι ℂ h) =
    translatedTrace (π.twistedOperator (h.convolution k)) a
  unfold translatedTrace
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change π.action (a * FreeAlgebra.ι ℂ h) ((π.twistedOperator k).val x) =
    π.action a ((π.twistedOperator (h.convolution k)).val x)
  rw [map_mul, Module.End.mul_apply]
  apply congrArg (π.action a)
  rw [action, FreeAlgebra.lift_ι_apply]
  exact Subtype.ext (π.integrated_convolution h k (π.twist x)).symm

private theorem testTrace_of_zero {k : D.Test} (hk : π.twistedOperator k = 0)
    (a : D.TestAlgebra) : π.testTrace k a = 0 := by
  change translatedTrace (π.twistedOperator k) a = 0
  rw [hk]
  unfold translatedTrace
  rw [← map_zero (FiniteRankEnd.trace (V := π.core))]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  exact LinearMap.comp_zero _

end AdelicOmegaRep

variable {I : Type w} (π : I → AdelicOmegaRep.{u,v} D)

private def Vanishes (s : Finset I) (c : I → ℂ) (a : D.TestAlgebra) : Prop :=
  ∀ k : D.Test, ∑ i ∈ s, c i * (π i).testTrace k a = 0

/-- Starting with any common left factor, vanishing on all tests persists
when a word is inserted between that factor and the twisted test. -/
private theorem vanishes_mul (s : Finset I) (c : I → ℂ) (a : D.TestAlgebra) :
    ∀ b : D.TestAlgebra, Vanishes π s c b → Vanishes π s c (b * a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro b hb k
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    simp only [map_smul, smul_eq_mul, mul_left_comm (c _) r, ← Finset.mul_sum, hb k, mul_zero]
  | grade1 h =>
    intro b hb k
    simp only [AdelicOmegaRep.testTrace_mul_generator]
    exact hb _
  | mul a a' ih ih' =>
    intro b hb
    rw [← mul_assoc]
    exact ih' _ (ih _ hb)
  | add a a' ih ih' =>
    intro b hb k
    simp only [mul_add, map_add, Finset.sum_add_distrib, ih _ hb k, ih' _ hb k, add_zero]

private theorem vanishes_of_relation (s : Finset I) (c : I → ℂ)
    (hc : ∑ i ∈ s, c i • (π i).character = 0) (a : D.TestAlgebra) :
    Vanishes π s c a := by
  have hone : Vanishes π s c 1 := by
    intro k
    simpa only [AdelicOmegaRep.testTrace_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun hc k
  simpa only [one_mul] using vanishes_mul π s c a 1 hone

/-- Prescribe the value one at a chosen nonzero test operator and zero
on the rest of a finite family, dropping zero operators before interpolation. -/
private theorem isolate_character (hirr : ∀ i, (π i).IsIrreducible)
    (hneq : Pairwise (fun i j => ¬ Nonempty ((π i).core ≃ₗ[D.TestAlgebra] (π j).core)))
    (s : Finset I) (i : I) (hi : i ∈ s) :
    ∃ (k : D.Test) (a : D.TestAlgebra), (π i).testTrace k a = 1 ∧
      ∀ j ∈ s, j ≠ i → (π j).testTrace k a = 0 := by
  classical
  obtain ⟨k, hk⟩ := (π i).exists_twistedOperator_ne_zero (hirr i)
  let t := s.filter (fun j => (π j).twistedOperator k ≠ 0)
  have hs : ∀ j : t, IsSimpleModule D.TestAlgebra (π j.val).core := fun j => (hirr j.val).2
  obtain ⟨a, ha⟩ := finiteRankSeparation D.TestAlgebra t (fun j => (π j.val).core)
    (fun _ _ h => hneq (fun e => h (Subtype.ext e)))
    (fun j => (π j.val).exists_action (hirr j.val))
    (fun j => (π j.val).twistedOperator k) (fun j => (Finset.mem_filter.mp j.property).2)
    (fun j => if j.val = i then 1 else 0)
  refine ⟨k, a, ?_, ?_⟩
  · have he := ha ⟨i, Finset.mem_filter.mpr ⟨hi, hk⟩⟩
    rw [ite_eq_left rfl] at he
    exact he
  · intro j hj hji
    by_cases hjk : (π j).twistedOperator k = 0
    · exact (π j).testTrace_of_zero hjk a
    · have he := ha ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩⟩
      rw [ite_eq_right hji] at he
      exact he

/-- Independence of the twisted adelic characters on compact-finite tests. -/
theorem adelicCharacterIndependence : AdelicCharacterIndependenceStatement.{u,v,w} := by
  intro F _ _ G _ _ D I π hirr hneq
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  obtain ⟨k, a, h1, h0⟩ := isolate_character π hirr hneq s i hi
  have hv := vanishes_of_relation π s c hc a k
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [h0 j hj hji, mul_zero]),
    h1, mul_one] at hv
  exact hv

end Langlands.Stabilization.Spectral
