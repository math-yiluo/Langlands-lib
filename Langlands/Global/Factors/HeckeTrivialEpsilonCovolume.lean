import Langlands.Global.Factors.HeckeEpsilonProduct
import Langlands.Global.Factors.RelativeWeilAssemblyHecke

/-! # The unshifted epsilon factor of the trivial Hecke character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.HeckeFunctionalEquation

open NumberField CompletionPadic Langlands.HarmonicAnalysis MeasureTheory
open LocalFactor.Archimedean LocalFactor.PadicAbelian
open FunctionalEquationComparison.RelativeWeilEngine
open scoped BigOperators Classical NNReal NumberField

universe u

/-- The trivial real character in the archimedean Hecke functional equation. -/
def trivialRealCharacterData : RealCharacterData where
  character := 1
  parity := 0
  exponent := 0
  character_eq _ := by simp

/-- The trivial complex character in the archimedean Hecke functional equation. -/
def trivialComplexCharacterData : ComplexCharacterData where
  character := 1
  weight := 0
  exponent := 0
  character_eq _ := by simp

variable {K : Type u} [Field K] [NumberField K]

theorem isRealCharacterPresentation_trivial {v : InfinitePlace K} (hv : v.IsReal) :
    IsRealCharacterPresentation hv ((1 : HeckeCharacter K).infiniteComponent v)
      trivialRealCharacterData := fun _ => rfl

theorem isComplexCharacterPresentation_trivial {v : InfinitePlace K} (hv : v.IsComplex) :
    IsComplexCharacterPresentation hv ((1 : HeckeCharacter K).infiniteComponent v)
      trivialComplexCharacterData := fun _ => rfl

variable (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μ : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))

/-- The unshifted trivial epsilon factor is inverse to the self-dual mass of
the completed integers. -/
theorem finiteEpsilon_trivial_zero_mul_latticeMass (v : FinitePlace K) :
    finiteEpsilon 1 ψf μ v 0 * (Hecke.latticeMass (topologicalData v) (ψf v) (μ v) 0 : ℂ) = 1 := by
  let T := topologicalData v
  let := T.topology
  let : MeasurableSpace (padicField v).Carrier := borel _
  have hχ : T.multiplicativeConductor ((1 : HeckeCharacter K).finiteComponent v) = 0 :=
    (T.multiplicativeConductor_eq_zero_iff _).mpr (fun _ _ => rfl)
  set k := T.additiveConductor (ψf v)
  set q : ℝ := ((T.residueCardinality : ℕ) : ℝ)
  have hq : 0 < q := residueCardinality_pos' T
  have hexp : Complex.exp ((k : ℂ) * (Real.log q : ℂ)) = ((q ^ k : ℝ) : ℂ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_intCast, mul_comm]
  have heps : finiteEpsilon 1 ψf μ v 0 = (Hecke.latticeMass T (ψf v) (μ v) k : ℂ) := by
    change epsilon T ((1 : HeckeCharacter K).finiteComponent v) (ψf v) (μ v).val.measure 0 = _
    simp only [Langlands.LocalFactor.PadicAbelian.epsilon, epsilonAt, ite_eq_left hχ]
    change (1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (1 - 0) * (Real.log q : ℂ)) *
        ((μ v).val.measure (integerRing T)).toReal = _
    rw [one_zpow, one_mul, sub_zero, mul_one]
    rw [hexp, ← Complex.ofReal_mul, integerRing_eq_lattice_zero,
      ← Hecke.latticeMass, Hecke.latticeMass_eq T (ψf v) (μ v) k,
      Hecke.latticeMass_eq T (ψf v) (μ v) 0, zpow_zero, one_mul]
  rw [heps, mul_comm, ← Complex.ofReal_mul]
  have h := Hecke.latticeMass_mul_dual T (ψf v) (μ v) 0
  rw [sub_zero] at h
  exact_mod_cast h

private theorem realEpsilon_trivial_zero_mul_scale (a : ℝˣ) :
    (trivialRealCharacterData.epsilon a (NNReal.sqrt ‖(a : ℝ)‖₊)
      (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)) 0 : ℂ) *
      (Real.sqrt |(a : ℝ)| : ℂ) = 1 := by
  rw [RealCharacterData.coe_epsilon]
  simp only [trivialRealCharacterData, ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one, mul_one,
    Fin.val_zero, pow_zero, zero_sub, Complex.cpow_neg, Complex.cpow_one, Real.coe_sqrt,
    coe_nnnorm, Real.norm_eq_abs]
  rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero))]

private theorem complexEpsilon_trivial_zero_mul_scale (a : ℂˣ) :
    (trivialComplexCharacterData.epsilon a ‖(a : ℂ)‖₊
      (nnnorm_pos.mpr a.ne_zero) 0 : ℂ) * (‖(a : ℂ)‖ : ℂ) = 1 := by
  rw [ComplexCharacterData.coe_epsilon]
  simp only [trivialComplexCharacterData, ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one,
    mul_one, Int.natAbs_zero, pow_zero, zero_sub, mul_neg, Complex.cpow_neg, coe_nnnorm]
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    mul_right_comm, ← sq, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr a.ne_zero)))]

variable (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

/-- The product of the actual finite and archimedean epsilon factors of the
trivial character, over the given finite set and all infinite places. -/
def trivialHeckeEpsilon (S : Finset (FinitePlace K)) (s : ℂ) : ℂ :=
  (∏ v ∈ S, finiteEpsilon 1 ψf μ v s) *
    heckeInfiniteEpsilon (fun _ => trivialRealCharacterData)
      (fun _ => trivialComplexCharacterData) aR aC s

variable (ψ : UnitaryAdditiveCharacter (Adeles K))

/-- The unshifted global epsilon factor of the trivial Hecke character equals
the covolume of the integer lattice for real Lebesgue and twice complex
Lebesgue measure. The finite set contains the nonzero additive conductors. -/
def HeckeTrivialEpsilonCovolumeStatement : Prop :=
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ S : Finset (FinitePlace K),
    (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0) →
    trivialHeckeEpsilon ψf μ aR aC S 0 =
      (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
        ZLattice.covolume (mixedEmbedding.idealLattice K
          (Hecke.latticeIdeal (0 : FinitePlace K →₀ ℤ))) : ℝ) : ℂ)

theorem heckeTrivialEpsilonCovolume : HeckeTrivialEpsilonCovolumeStatement ψf μ aR aC ψ := by
  classical
  intro hdiag hf hR hC S hS
  let rf (v : {v : InfinitePlace K // v.IsReal}) : ℝ := Real.sqrt |(aR v : ℝ)|
  let cf (v : {v : InfinitePlace K // v.IsComplex}) : ℝ := ‖(aC v : ℂ)‖
  let ff (v : FinitePlace K) : ℝ := Hecke.latticeMass (topologicalData v) (ψf v) (μ v) 0
  let m : ℝ := ((∏ v, rf v) * ∏ v, cf v) * ∏ v ∈ S, ff v
  let b : ℝ := (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
    ZLattice.covolume (mixedEmbedding.idealLattice K
      (Hecke.latticeIdeal (0 : FinitePlace K →₀ ℤ)))
  let d := additiveConductorDivisor ψ hdiag ψf hf aR hR aC hC
  have hd : d.support ⊆ S := by
    intro v hv
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hv) (hS v hn)
  have htam := Hecke.mixedGaussianConst_mul_covolume_mul_prod_latticeMass
    (fun v => (aR v).ne_zero) (fun v => (aC v).ne_zero)
    (additiveProductFormula_of_global ψ hdiag ψf hf aR hR aC hC) d
    (fun _ => rfl) μ 0 S (by simp) hd
  have hbm : b * m = 1 := by
    change Hecke.mixedGaussianConst (fun v => (aR v : ℝ)) (fun v => (aC v : ℂ)) *
      ZLattice.covolume (mixedEmbedding.idealLattice K
        (Hecke.latticeIdeal (0 : FinitePlace K →₀ ℤ))) * (∏ v ∈ S, ff v) = 1 at htam
    unfold Hecke.mixedGaussianConst at htam
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at htam
    dsimp only [b, m, rf, cf]
    linear_combination htam
  have hef : (∏ v ∈ S, finiteEpsilon 1 ψf μ v 0) * (∏ v ∈ S, (ff v : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => finiteEpsilon_trivial_zero_mul_latticeMass ψf μ v)
  have her : (∏ v, (trivialRealCharacterData.epsilon (aR v) (NNReal.sqrt ‖(aR v : ℝ)‖₊)
        (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr (aR v).ne_zero)) 0 : ℂ)) *
      (∏ v, (rf v : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => realEpsilon_trivial_zero_mul_scale (aR v))
  have hec : (∏ v, (trivialComplexCharacterData.epsilon (aC v) ‖(aC v : ℂ)‖₊
        (nnnorm_pos.mpr (aC v).ne_zero) 0 : ℂ)) * (∏ v, (cf v : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => complexEpsilon_trivial_zero_mul_scale (aC v))
  have hem : trivialHeckeEpsilon ψf μ aR aC S 0 * (m : ℂ) = 1 := by
    change trivialHeckeEpsilon ψf μ aR aC S 0 *
      ((((∏ v, rf v) * ∏ v, cf v) * ∏ v ∈ S, ff v : ℝ) : ℂ) = 1
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, trivialHeckeEpsilon, heckeInfiniteEpsilon]
    have hprod :=
      congrArg₂ (· * ·) (congrArg₂ (· * ·) hef her) hec
    simp only [mul_one] at hprod
    convert hprod using 1
    ring
  have hbm' : (b : ℂ) * (m : ℂ) = 1 := by exact_mod_cast hbm
  change trivialHeckeEpsilon ψf μ aR aC S 0 = (b : ℂ)
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hbm'.trans_ne one_ne_zero)) (hem.trans hbm'.symm)

end Langlands.Global.HeckeFunctionalEquation
