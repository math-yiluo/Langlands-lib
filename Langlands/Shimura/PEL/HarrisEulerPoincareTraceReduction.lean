import Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Analysis.OperatorTraceProof

/-! # Kottwitz's Lemma 3.2 for the Harris similitude group from four inputs

The Euler–Poincaré function of Clozel and Delorme, the determination of traces by
tempered traces, the relative Lie algebra cohomology of the discrete-series packet
and its vanishing on the other tempered representations together imply the summed
form of Kottwitz's Lemma 3.2, `HarrisEulerPoincareTraceStatement`.

The proof compares the sum of the signed pseudo-coefficients with the Euler–Poincaré
function divided by the component count: their difference is a centrally covariant
test function with trace `0` on every tempered representation with central
character `χ⁻¹`, hence with trace `0` on every representation with that central
character. Along the way the file shows that finite linear combinations of test
functions are test functions, that traces are linear in the test function, and that
the Euler–Poincaré characteristic is invariant under equivalence. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

attribute [local instance 100] LieRing.ofAssociativeRing

section LinearCombination

variable {A : Type w} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}

/-- A finite linear combination `∑ i, c i • f i` of test functions with the same
central character. -/
def TestFunction.linearCombination {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → TestFunction σ χ) : TestFunction σ χ where
  toFun g := ∑ i, c i * (f i).toFun g
  smooth := by
    have key (s : Finset ι) : σ.IsSmoothReal fun g => ∑ i ∈ s, c i * (f i).toFun g := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact AlgebraInvolution.isSmoothReal_const 0
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((f i).smooth.const_smul (c i)).add ih
    exact key Finset.univ
  compact := by
    have key (s : Finset ι) :
        HasCompactSupport fun g : normOne σ => ∑ i ∈ s, c i * (f i).toFun g := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((f i).compact.mul_left (f := fun _ => c i)).add ih
    exact key Finset.univ
  equivariant r g := by
    simp only [TestFunction.equivariant, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem TestFunction.linearCombination_apply {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → TestFunction σ χ) (g : σ.Points ℝ) :
    (TestFunction.linearCombination c f).toFun g = ∑ i, c i * (f i).toFun g := rfl

end LinearCombination

section CohomologyTransport

variable {K 𝔩 V V' X : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup X] [Module ℂ X]
  {ρV : Representation ℂ K V} {πV : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρV' : Representation ℂ K V'} {πV' : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V'}
  (τK : Representation ℂ K X) (τ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ X)

/-- A map of `(𝔩, K)`-modules tensored with the identity of the coefficients. -/
private def tensorIntertwiner (b : V →ₗ[ℂ] V') (hK : ∀ k x, b (ρV k x) = ρV' k (b x))
    (hL : ∀ Y x, b (πV Y x) = πV' Y (b x)) :
    HarishChandraPair.coefficientIntertwiners (ρV.tprod τK) (lieTensorRepresentation πV τ)
      (ρV'.tprod τK) (lieTensorRepresentation πV' τ) :=
  ⟨b.rTensor X, HarishChandraPair.mem_coefficientIntertwiners.mpr (by
    constructor
    · intro k
      change ∀ t, ((b.rTensor X).comp ((ρV.tprod τK) k)) t =
        (((ρV'.tprod τK) k).comp (b.rTensor X)) t
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul, hK]
    · intro Y
      change ∀ t, ((b.rTensor X).comp (lieTensorRepresentation πV τ Y)) t =
        ((lieTensorRepresentation πV' τ Y).comp (b.rTensor X)) t
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, lieTensorRepresentation_tmul, map_add,
        LinearMap.rTensor_tmul, hL])⟩

/-- An isomorphism of `(𝔩, K)`-modules induces isomorphisms of the relative cohomology
of their tensor products with fixed coefficients. -/
private def tensorCohomologyEquiv (Pr : HarishChandraPair K 𝔩) (b : V ≃ₗ[ℂ] V')
    (hK : ∀ k x, b (ρV k x) = ρV' k (b x)) (hL : ∀ Y x, b (πV Y x) = πV' Y (b x))
    (q : ℕ) :
    Pr.tensorCohomology ρV πV τK τ q ≃ₗ[ℂ] Pr.tensorCohomology ρV' πV' τK τ q :=
  have hK' : ∀ k y, b.symm (ρV' k y) = ρV k (b.symm y) := fun k y =>
    b.injective (by rw [b.apply_symm_apply, hK, b.apply_symm_apply])
  have hL' : ∀ Y y, b.symm (πV' Y y) = πV Y (b.symm y) := fun Y y =>
    b.injective (by rw [b.apply_symm_apply, hL, b.apply_symm_apply])
  LinearEquiv.ofLinearMap
    (Pr.cohomologyMap (tensorIntertwiner τK τ b.toLinearMap hK hL) q)
    (Pr.cohomologyMap (tensorIntertwiner τK τ b.symm.toLinearMap hK' hL') q)
    (by
      rw [← HarishChandraPair.cohomologyMap_comp]
      have hid : HarishChandraPair.coefficientIntertwinersComp
          (tensorIntertwiner τK τ b.symm.toLinearMap hK' hL')
          (tensorIntertwiner τK τ b.toLinearMap hK hL) =
          HarishChandraPair.coefficientIntertwinersId _ _ := by
        apply Subtype.ext
        apply TensorProduct.ext'
        intro x y
        change (b.toLinearMap.rTensor X) (b.symm.toLinearMap.rTensor X (x ⊗ₜ y)) = x ⊗ₜ y
        simp
      rw [hid, HarishChandraPair.cohomologyMap_id])
    (by
      rw [← HarishChandraPair.cohomologyMap_comp]
      have hid : HarishChandraPair.coefficientIntertwinersComp
          (tensorIntertwiner τK τ b.toLinearMap hK hL)
          (tensorIntertwiner τK τ b.symm.toLinearMap hK' hL') =
          HarishChandraPair.coefficientIntertwinersId _ _ := by
        apply Subtype.ext
        apply TensorProduct.ext'
        intro x y
        change (b.symm.toLinearMap.rTensor X) (b.toLinearMap.rTensor X (x ⊗ₜ y)) = x ⊗ₜ y
        simp
      rw [hid, HarishChandraPair.cohomologyMap_id])

end CohomologyTransport

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

omit [IsScalarTower E F A] in
/-- A linear combination of centrally covariant test functions is centrally covariant. -/
theorem isCentrallyCovariant_linearCombination {χ : Subgroup.center G →* ℂˣ}
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → TestFunction σ χ)
    (hf : ∀ i, IsCentrallyCovariant D (f i)) :
    IsCentrallyCovariant D (TestFunction.linearCombination c f) := by
  intro z g
  rw [TestFunction.linearCombination_apply, TestFunction.linearCombination_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hf i z g]; ring

namespace RealRepresentation

variable {D C}

/-- The trace of a linear combination of test functions is the linear combination of
their traces. -/
theorem hasTrace_linearCombination (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁)
    {χ : Subgroup.center G →* ℂˣ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → TestFunction σ χ) (z : ι → ℂ) (hf : ∀ i, P.HasTrace μ (f i).toFun (z i)) :
    P.HasTrace μ (TestFunction.linearCombination c f).toFun (∑ i, c i * z i) := by
  classical
  choose T hclass htrace hT using hf
  have hsum (s : Finset ι) :
      IsTraceClass (∑ i ∈ s, c i • T i) ∧
        operatorTrace (∑ i ∈ s, c i • T i) = ∑ i ∈ s, c i * z i := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, operatorTrace_zero] using
        And.intro (isTraceClass_zero (E := P.Space)) (rfl : (0 : ℂ) = 0)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hci := isTraceClass_smul (c i) _ (hclass i)
      exact ⟨isTraceClass_add _ _ hci ih.1,
        (operatorTrace_add _ _ hci ih.1).trans (congrArg₂ (· + ·)
          ((operatorTrace_smul (c i) _ (hclass i)).trans (congrArg (c i * ·) (htrace i)))
          ih.2)⟩
  refine ⟨∑ i, c i • T i, (hsum Finset.univ).1, (hsum Finset.univ).2, ?_⟩
  intro x
  have hpoint (g : G₁) :
      (TestFunction.linearCombination c f).toFun g • P.action g x =
        ∑ i, c i • ((f i).toFun g • P.action g x) := by
    simp only [TestFunction.linearCombination_apply, Finset.sum_smul, mul_smul]
  simp_rw [hpoint]
  have hint (i : ι) : Integrable (fun g : G₁ => c i • ((f i).toFun g • P.action g x)) μ :=
    (hT i x).1.smul (c i)
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  simp only [_root_.sum_apply, _root_.smul_apply, integral_smul,
    fun i => (hT i x).2]

private def compactIntertwiningMap {P Q : RealRepresentation.{u,v,w,h} D C}
    (e : P.Space ≃L[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x)) :
    Representation.IntertwiningMap (P.linearAction.comp (Subgroup.subtype K∞))
      (Q.linearAction.comp (Subgroup.subtype K∞)) where
  toLinearMap := e.toLinearEquiv.toLinearMap
  isIntertwining' k := LinearMap.ext (he k.val)

/-- A bounded equivalence restricts to a linear equivalence of the `K_∞`-finite vectors. -/
private def finitePartEquiv {P Q : RealRepresentation.{u,v,w,h} D C}
    (e : P.Space ≃L[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x)) :
    P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule :=
  { (Langlands.FiniteVectors.map (compactIntertwiningMap e he)).toLinearMap with
    invFun := fun x => Langlands.FiniteVectors.map
      (compactIntertwiningMap e.symm (fun g y =>
        e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply]))) x
    left_inv := fun x => Subtype.ext (show e.symm (e x.val) = x.val from e.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (show e (e.symm x.val) = x.val from e.apply_symm_apply _) }

private theorem finitePartEquiv_compact {P Q : RealRepresentation.{u,v,w,h} D C}
    (e : P.Space ≃L[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x))
    (k : K∞) (x : P.finitePart.toSubmodule) :
    finitePartEquiv e he (P.compactAction k x) = Q.compactAction k (finitePartEquiv e he x) :=
  Subtype.ext (he k.val x.val)

/-- The restriction of a bounded equivalence to the finite vectors intertwines the
differentiated actions. -/
private theorem finitePartEquiv_lie {P Q : RealRepresentation.{u,v,w,h} D C}
    (e : P.Space ≃L[ℂ] Q.Space) (he : ∀ g x, e (P.action g x) = Q.action g (e x))
    (X : 𝔤) (x : P.finitePart.toSubmodule) :
    finitePartEquiv e he (P.lie X x) = Q.lie X (finitePartEquiv e he x) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hP := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (P.differentiates X x)
    have hQ := Q.differentiates X (finitePartEquiv e he x)
    have hpq :
        (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space))) =
          fun t => Q.action (D.pointsExp C (t • X)) (e x) :=
      funext fun _ => he _ _
    change HasDerivAt (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space)))
      (e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)) 0 at hP
    change HasDerivAt (fun t : ℝ => Q.action (D.pointsExp C (t • X)) (e x))
      (Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquiv e he x) : Q.Space) 0 at hQ
    rw [hpq] at hP
    have h0 : finitePartEquiv e he (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finitePartEquiv e he x) := Subtype.ext (hP.unique hQ)
    simpa only [hc, map_smul, LinearMap.smul_apply] using
      congrArg (fun y : Q.finitePart.toSubmodule => c • y) h0
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Equivalent Hilbert realizations have isomorphic relative Lie algebra cohomology
with coefficients in `ξ`, so the same Euler–Poincaré characteristic. -/
theorem IsEquivalent.eulerPoincare_eq {P Q : RealRepresentation.{u,v,w,h} D C}
    (hPQ : P.IsEquivalent Q) : eulerPoincare D C ρ P = eulerPoincare D C ρ Q := by
  obtain ⟨e, he⟩ := hPQ
  unfold eulerPoincare
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearEquiv.finrank_eq (tensorCohomologyEquiv (D.coefficientKRepresentation C ρ)
    (D.coefficientLie ρ) (D.archimedeanPair C) (finitePartEquiv e he)
    (finitePartEquiv_compact e he) (finitePartEquiv_lie e he) i)]

end RealRepresentation

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The Euler–Poincaré characteristic of a representation whose relative cohomology
has dimension `N` in degree `n - 1` and vanishes in the other degrees is `(-1)^(n-1) N`. -/
theorem eulerPoincare_eq_of_finrank {P : RealRepresentation.{u,v,w,h} D C} (N : ℕ)
    (hP : ∀ i : ℕ, Module.finrank ℂ (relativeCohomology D C ρ P i) = if i = n - 1 then N else 0) :
    eulerPoincare D C ρ P = (-1 : ℂ) ^ (n - 1) * N := by
  unfold eulerPoincare
  simp only [hP, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (2 * (n - 1) + 1)) (n - 1),
    ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- The Euler–Poincaré characteristic vanishes when every relative cohomology group
vanishes. -/
theorem eulerPoincare_eq_zero_of_subsingleton {P : RealRepresentation.{u,v,w,h} D C}
    (hP : ∀ i : ℕ, Subsingleton (relativeCohomology D C ρ P i)) :
    eulerPoincare D C ρ P = 0 := by
  unfold eulerPoincare
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hP i
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

variable [FiniteDimensional L W]

/-- The four inputs of `HarrisEulerPoincareTraceInputsStatement` imply the summed form
of Kottwitz's Lemma 3.2. -/
def HarrisEulerPoincareTraceReductionStatement : Prop :=
  HarrisEulerPoincareTraceInputsStatement.{u,v,w,a,h} D C ρ →
    HarrisEulerPoincareTraceStatement.{u,v,w,a,h} D C ρ

theorem harrisEulerPoincareTraceReduction :
    HarrisEulerPoincareTraceReductionStatement.{u,v,w,a,h} D C ρ := by
  classical
  rintro ⟨hEP, hdet, hcoh, hvanish⟩ hρ χ hχ μ hμ m packet f hdistinct hmem hexhaust hcov hf
    P hP
  obtain ⟨fEP, hcovEP, htrEP⟩ := hEP hρ χ hχ μ hμ
  have hcc : (componentCount σ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (harrisKottwitzComponents D C).2.ne'
  -- The difference of the summed pseudo-coefficients and the scaled Euler–Poincaré function.
  let g : Option (Fin m) → TestFunction σ χ := fun o => o.elim fEP f
  let c : Option (Fin m) → ℂ := fun o => o.elim (-(componentCount σ : ℂ)⁻¹) fun _ => 1
  let H := TestFunction.linearCombination c g
  have hHcov : IsCentrallyCovariant D H :=
    isCentrallyCovariant_linearCombination D c g fun o => by
      cases o with
      | none => exact hcovEP
      | some i => exact hcov i
  have htraceH (Q : RealRepresentation.{u,v,w,h} D C)
      (hQ : HasCentralCharacter σ Q.linearAction χ⁻¹) (z : Fin m → ℂ)
      (hz : ∀ i, Q.HasTrace μ (f i).toFun (z i)) :
      Q.HasTrace μ H.toFun (∑ i, z i - eulerPoincare D C ρ Q / componentCount σ) := by
    have hH := Q.hasTrace_linearCombination μ c g
      (fun o => o.elim (eulerPoincare D C ρ Q) z) fun o => by
        cases o with
        | none => exact htrEP Q hQ
        | some i => exact hz i
    have hval : ∑ o, c o * (fun o => o.elim (eulerPoincare D C ρ Q) z) o =
        ∑ i, z i - eulerPoincare D C ρ Q / componentCount σ := by
      simp only [Fintype.sum_option, c, Option.elim, one_mul]
      ring
    rwa [hval] at hH
  -- The difference has trace `0` on every tempered representation with central
  -- character `χ⁻¹`.
  have htemp (Q : RealRepresentation.{u,v,w,h} D C)
      (hQ : HasCentralCharacter σ Q.linearAction χ⁻¹) (hQt : Q.IsTempered μ) :
      Q.HasTrace μ H.toFun 0 := by
    have hH := htraceH Q hQ _ fun i => (hf i).1 Q hQ hQt
    by_cases hin : ∃ i, Q.IsEquivalent (packet i)
    · obtain ⟨i, hi⟩ := hin
      have hsum : ∑ j, (if Q.IsEquivalent (packet j) then (-1 : ℂ) ^ (n - 1) else 0) =
          (-1 : ℂ) ^ (n - 1) := by
        rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hj =>
          hdistinct hji (hj.symm.trans hi)) (fun hi' => absurd (Finset.mem_univ i) hi'),
          ite_eq_left hi]
      have hEPQ : eulerPoincare D C ρ Q = (-1 : ℂ) ^ (n - 1) * componentCount σ := by
        rw [RealRepresentation.IsEquivalent.eulerPoincare_eq ρ hi]
        exact eulerPoincare_eq_of_finrank D C ρ _ (hcoh hρ χ hχ μ hμ (packet i) (hmem i))
      rwa [hsum, hEPQ, mul_div_assoc, div_self hcc, mul_one, sub_self] at hH
    · have hnot : ¬ IsPacketMember D C ρ μ χ Q := fun hQm => hin (hexhaust Q hQm)
      have hsum : ∑ j, (if Q.IsEquivalent (packet j) then (-1 : ℂ) ^ (n - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => hin ⟨j, hj⟩
      rwa [hsum, eulerPoincare_eq_zero_of_subsingleton D C ρ
        (hvanish hρ χ hχ μ hμ Q hQ hQt hnot), zero_div, sub_self] at hH
  -- Every representation with central character `χ⁻¹` has traces on the `f i`.
  have hexists (i : Fin m) : ∃ z, P.HasTrace μ (f i).toFun z := by
    by_cases hd : HasDualInfinitesimalCharacter D C ρ P
    · obtain ⟨z, hz⟩ := ((hf i).2 P hP).2 hd
      exact ⟨_, hz⟩
    · exact ⟨0, ((hf i).2 P hP).1 hd⟩
  choose z hz using hexists
  refine ⟨z, hz, ?_⟩
  have h0 := hdet χ μ hμ H hHcov htemp P hP _ (htraceH P hP z hz)
  exact sub_eq_zero.mp h0

end Langlands.Shimura.KottwitzReal
