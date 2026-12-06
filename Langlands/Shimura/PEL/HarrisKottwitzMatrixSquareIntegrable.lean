import Langlands.Representation.Archimedean.IsotypicHilbertEvaluation
import Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors
import Langlands.Representation.Archimedean.IsotypicSquareIntegrable
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Square-integrability in the signature unitary product -/

noncomputable section

open Langlands.Archimedean MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzReal

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "J" => harrisMatrixCompactComplement n d
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "commutes" => harrisMatrixCompactComplement_commute n d

/-- Every Haar measure on the signature matrix group tests the same \(L^2\)
functions as product Haar measure in the two factors. -/
theorem harrisMatrix_memLp_product_iff [Finite I]
    (ω : Measure U) (μ : Measure U₁) (ν : Measure J)
    [ω.IsHaarMeasure] [μ.IsHaarMeasure] [ν.IsHaarMeasure] (f : U → ℂ) :
    MemLp f 2 ω ↔ MemLp (fun p : U₁ × J => f (inc p.1 * p.2)) 2 (μ.prod ν) := by
  let ω₀ := harrisMatrixUnitaryProductMeasure n d μ ν
  obtain ⟨hω₀, hpull⟩ := harrisMatrixUnitaryProductMeasure_statement n d μ ν
    inferInstance inferInstance
  let : ω₀.IsHaarMeasure := hω₀
  let : LocallyCompactSpace U := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (I → Fin n → Fin n → ℂ))
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (I → Matrix (Fin n) (Fin n) ℂ)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine Iff.trans ?_ (hpull f)
  change MemLp f 2 ω ↔ MemLp f 2 ω₀
  constructor
  · intro hf
    rw [isMulLeftInvariant_eq_smul ω₀ ω]
    exact hf.smul_measure_nnreal
  · intro hf
    rw [isMulLeftInvariant_eq_smul ω ω₀]
    exact hf.smul_measure_nnreal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "P" => ↥(multiplicitySpace π J τ)
local notation "H" => PiLp 2 (fun _ : Fin m => P)
local notation "α" => multiplicityAction π J τ inc commutes
local notation "κ" => harrisMatrixCompactAction n I d π
local notation "κ₁" => harrisMatrixCompactAction n Unit () α
local notation "Vfin" => (FiniteVectors.subrepresentation κ).toSubmodule
local notation "Pfin" => (FiniteVectors.subrepresentation κ₁).toSubmodule

/-- For a continuous irreducible unitary signature-matrix representation and
a nonzero compact-complement type, the discrete-series test on the full group
is equivalent to the test for the multiplicity action at the distinguished place. -/
def HarrisMatrixMultiplicitySquareIntegrabilityStatement [Finite I] [CompleteSpace V] : Prop :=
  ∀ (ω : Measure U) (μ : Measure U₁) (ν : Measure J),
    ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    IsContinuousRepresentation π → IsTopologicallyIrreducible π →
    (∀ (g : U) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    Continuous τ → (∀ k, τ k ∈ Matrix.unitaryGroup (Fin m) ℂ) →
    (∀ W : Submodule ℂ (Fin m → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    Nontrivial P →
    (IsHarrisMatrixDiscreteSeries n I d (V := V) π ω ↔
      IsHarrisMatrixDiscreteSeries n Unit () (V := P) α μ)

theorem harrisMatrixMultiplicitySquareIntegrability [Finite I] [CompleteSpace V] :
    HarrisMatrixMultiplicitySquareIntegrabilityStatement n d π τ := by
  intro ω μ ν hω hμ hν hπ hπi hπu hτ hτu hτi hP
  let : ω.IsHaarMeasure := hω
  let : μ.IsHaarMeasure := hμ
  let : ν.IsHaarMeasure := hν
  let : CompactSpace J := compactSpace_harrisMatrixCompactComplement n d
  have hαu := inner_multiplicityAction π J τ inc commutes (fun a => hπu (inc a))
  have hπJ (k : J) := hπu (k : U)
  constructor
  · intro h
    refine ⟨hαu, ?_⟩
    intro x y
    have hm : 0 < m := by
      let : Nontrivial P := hP
      obtain ⟨z, hz⟩ := exists_ne (0 : P)
      by_contra! hm
      exact hz (Subtype.ext (PiLp.ext fun i =>
        (Nat.not_lt_of_ge (hm.trans (Nat.zero_le i.val)) i.isLt).elim))
    let i : Fin m := ⟨0, hm⟩
    let coord := finiteCoord (π := π) (τ := τ) (hcomm := commutes)
      (harrisMatrixUnitaryProduct_factors n d) i
    let f : U → ℂ := fun g => ⟪(coord x : V), π g (coord y : V)⟫_ℂ
    have hprod := (harrisMatrix_memLp_product_iff n d ω μ ν f).mp (h.2 (coord x) (coord y))
    exact ((isotypicCoefficientSquareIntegrability π J τ inc commutes μ ν
      inferInstance inferInstance inferInstance inferInstance inferInstance
      hπ (continuous_harrisMatrixFactorInclusion n d) hτ hπJ hτu hτi x.val y.val i).1).mp hprod
  · intro h
    refine ⟨hπu, ?_⟩
    intro x y
    have hgen (g : U) : ∃ (a : U₁) (k : J), g = inc a * k :=
      ⟨((harrisMatrixUnitaryProductEquiv n d).symm g).1,
        ((harrisMatrixUnitaryProductEquiv n d).symm g).2,
        ((harrisMatrixUnitaryProductEquiv n d).apply_symm_apply g).symm⟩
    obtain ⟨e, he⟩ := isotypicHilbertEvaluation π J τ inc commutes hπJ hτu hτi hπi hgen hP
    have he₁ (a : U₁) (z : H) :
        e (WithLp.toLp 2 fun i => α a (z i)) = π (inc a) (e z) := by
      simpa [Matrix.one_apply] using he a (1 : J) z
    have hfin (z : Vfin) (i : Fin m) : e.symm (z : V) i ∈ Pfin := by
      let f : V →ₗ[ℂ] P := (PiLp.proj 2 (fun _ : Fin m => P) i).toLinearMap.comp
        e.symm.toLinearEquiv.toLinearMap
      let Z := (FiniteVectors.orbitSpan κ (z : V)).map f
      let : Module.Finite ℂ (FiniteVectors.orbitSpan κ (z : V)) := z.property
      let : Module.Finite ℂ Z := Module.Finite.map _ _
      change Module.Finite ℂ (FiniteVectors.orbitSpan κ₁ (f z))
      apply Submodule.finiteDimensional_of_le (S₂ := Z)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      let k : harrisUnitaryCompact n I d :=
        ⟨inc a.val, harrisMatrixFactorInclusion_mem n d a.val a.property⟩
      have hcoord : κ₁ a (f z) = f (κ k z) := by
        change α a.val (e.symm (z : V) i) = e.symm (π (inc a.val) (z : V)) i
        have heq := congrArg e.symm (he₁ a.val (e.symm (z : V)))
        rw [e.symm_apply_apply, e.apply_symm_apply] at heq
        exact congrArg (fun w : H => w i) heq
      change κ₁ a (f z) ∈ Z
      rw [hcoord]
      exact Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan κ k (z : V))
    let v := e.symm (x : V)
    let w := e.symm (y : V)
    let f : U → ℂ := fun g => ⟪(x : V), π g (y : V)⟫_ℂ
    apply (harrisMatrix_memLp_product_iff n d ω μ ν f).mpr
    have hcoeff (p : U₁ × J) :
        f (inc p.1 * p.2) = ∑ i, ∑ j, τ p.2 i j * ⟪v i, α p.1 (w j)⟫_ℂ := by
      let z : H := WithLp.toLp 2 fun i => ∑ j, τ p.2 i j • α p.1 (w j)
      let : InnerProductSpace ℂ H :=
        PiLp.innerProductSpace (𝕜 := ℂ) (fun _ : Fin m => P)
      calc
        f (inc p.1 * p.2) = ⟪e v, e z⟫_ℂ := by
          rw [show e z = π (inc p.1 * p.2) (e w) from he p.1 p.2 w]
          simp only [f, v, w, e.apply_symm_apply]
        _ = ⟪v, z⟫_ℂ := e.inner_map_map v z
        _ = _ := by
          change (∑ i, ⟪v i, z i⟫_ℂ) = _
          refine Finset.sum_congr rfl fun i _ => ?_
          change ⟪v i, ∑ j, τ p.2 i j • α p.1 (w j)⟫_ℂ = _
          rw [inner_sum]
          exact Finset.sum_congr rfl fun j _ => inner_smul_right (v i) (α p.1 (w j)) (τ p.2 i j)
    simp only [hcoeff]
    refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
    have hμij : MemLp (fun a : U₁ => ⟪v i, α a (w j)⟫_ℂ) 2 μ :=
      h.2 ⟨v i, hfin x i⟩ ⟨w j, hfin y j⟩
    have hc : Continuous (fun k : J => τ k i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hτ)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    have hνij : MemLp (fun p : U₁ × J => τ p.2 i j) ∞ (μ.prod ν) :=
      memLp_top_of_bound (hc.measurable.comp measurable_snd).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => hC p.2 (Set.mem_univ _))
    exact hνij.fun_mul (hμij.comp_fst ν)

end Langlands.Shimura.KottwitzReal
