import Langlands.Global.GeneralLinearResidualBlockSwapGramShift

/-! # Interchanging the compact average and the Gram contour -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Filter Complex Set
open scoped ComplexConjugate

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

local notation "H" => (Fin 1 → ℝ)
local notation "Z" a:max x:max => ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * I)

/-- Joint measurability on all sufficiently far right Gram contours follows
from meromorphic continuation of the scalar coordinates of a finite-dimensional family. -/
theorem exists_aeMeasurable_gramLine_of_finiteDimensional
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] (X → ℂ)) (hL : ∀ v, AEMeasurable (L v) ν)
    (f : ℂ → E) {cond : Prop}
    (hp : ∀ ℓ : Module.Dual ℂ E, HasContinuationWithPoleProfile (fun z => ℓ (f z)) cond) :
    ∃ b : ℝ, ∀ a : ℝ, b < a → AEMeasurable (fun p : X × H => L (f (Z a (p.2))) p.1)
      (ν.prod volume) := by
  let e := Module.finBasis ℂ E
  choose b M hm he _ using fun j => hp (e.coord j)
  refine ⟨∑ j, |b j|, fun a ha => ?_⟩
  let z (x : H) := Z a x
  have hz : Measurable z := (show Continuous z by unfold z; fun_prop).measurable
  have hsum : AEMeasurable (fun p : X × H => ∑ j, M j (z p.2) * L (e j) p.1)
      (ν.prod volume) := by
    refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
    exact (((hm j).measurable.comp hz).aemeasurable.comp_snd).mul (hL (e j)).comp_fst
  apply hsum.congr
  refine Eventually.of_forall fun p => ?_
  have hj (j) : b j < (z p.2).re := lt_re_of_sum_abs_lt b (by simpa [z] using ha) j
  simp_rw [fun j => he j (z p.2) (hj j)]
  have eq := congrArg (fun v => L v p.1) (e.sum_repr (f (z p.2)))
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply] using eq

/-- Absolute integrability on the product and interchange with the compact average
for every continuous weight of quadratic decay on this line. -/
def HasGramLineInterchange (ν : Measure X) (f : X → ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ W : ℂ → ℂ, Continuous W → ∀ C : ℝ, 0 ≤ C →
    (∀ z : ℂ, z.re ∈ Icc a a → (1 + |z.im|) ^ 2 * ‖W z‖ ≤ C) →
    Integrable (fun p : X × H => blockSwapGramLineValue (W * f p.1) a p.2) (ν.prod volume) ∧
    (∫ k, ∫ x, blockSwapGramLineValue (W * f k) a x ∂volume ∂ν) =
      ∫ x, blockSwapGramLineValue (W * (fun z => ∫ k, f k z ∂ν)) a x

variable [IsFiniteMeasure ν]

theorem hasGramLineInterchange_of_bound (f : X → ℂ → ℂ) {a B : ℝ}
    (hm : AEMeasurable (fun p : X × H => f p.1 (Z a (p.2))) (ν.prod volume))
    (hb : ∀ (y : ℝ) (k : X), ‖f k ((a : ℂ) + (y : ℂ) * I)‖ ≤ B) :
    HasGramLineInterchange ν f a := by
  intro W hW C hC hdec
  have hw : Integrable (blockSwapGramLineValue W a) := by
    simpa only [show (fun _ : ℂ => (1 : ℂ)) = 1 from rfl, mul_one] using
      integrable_blockSwapGramLineValue (M := fun _ => 1) (fun _ => MeromorphicAt.const _ _)
        (B := 1) (fun _ _ => le_of_eq (norm_one)) hW hC hdec
  have hint : Integrable (Function.uncurry (fun k => blockSwapGramLineValue (W * f k) a))
      (ν.prod volume) := by
    have hz : Measurable (fun x : H => Z a x) := by fun_prop
    have hme := continuous_conj.measurable.comp_aemeasurable
      (((hW.measurable.comp hz).aemeasurable.comp_snd).mul hm)
    refine ((integrable_const (μ := ν) B).mul_prod hw.norm).mono' hme.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry, blockSwapGramLineValue, Pi.mul_apply, norm_conj, norm_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb (2 * Real.pi * p.2 0) p.1) (norm_nonneg (W (Z a (p.2))))
  refine ⟨hint, ?_⟩
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards with x
  simp only [blockSwapGramLineValue, Pi.mul_apply, integral_conj, integral_const_mul]

end Langlands.Global.CuspidalPairEisenstein
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "Q₁" => NormOneRationalQuotient F M
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

open private compactLeviPoint from Langlands.Global.GeneralLinearResidualBlockSwapCompactPairing

local notation "W" => blockSwapIntertwiningLineSpan F r t

set_option maxHeartbeats 3200000 in
/-- The order of integration in the compact-height Gram identity can be
reversed on every sufficiently far right line for the two-block swap. -/
theorem exists_hasGramLineInterchange_blockSwapLeviPairingOnLine
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)]
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf (MatrixRepresentation.standard (Fin N) 𝕜)
      J test) (hc : (fam).IsCuspidalAlong J test) {σ : ℝ} {cond : Prop}
    (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond) :
    ∃ b : ℝ, ∀ a : ℝ, b < a → HasGramLineInterchange dK
      (fun k : K => blockSwapLeviPairingOnLine F r t φ test k.val) a := by
  let rho := MatrixRepresentation.standard (Fin N) 𝕜
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hsrc := isAutomorphicOn_blockSwapSchemeSection F r t hφ hs
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  obtain ⟨a₁, ha₁⟩ := exists_integrable_blockSwapCompactLeviPairingIntegrand F r t rho (by omega)
    hs hρ hsrc ht hc
  obtain ⟨a₂, ha₂⟩ := exists_integrable_blockSwapLeviPairingOnLine F r t rho hs hρ hsrc ht hc
  obtain ⟨a₃, ha₃⟩ := exists_finiteDimensional_blockSwapIntertwiningLineSpan F r t hφ
  let s := max (max a₁ a₂) (max a₃ σ)
  have hs₁ : a₁ ≤ s := (le_max_left a₁ a₂).trans (le_max_left _ _)
  have hs₂ : a₂ ≤ s := (le_max_right a₁ a₂).trans (le_max_left _ _)
  have hs₃ : a₃ ≤ s := (le_max_left a₃ σ).trans (le_max_right _ _)
  have hsσ : σ ≤ s := (le_max_right a₃ σ).trans (le_max_right _ _)
  have hps := HasBlockSwapIntertwiningLinePoleProfile.of_le F r t hp hsσ
  let j := blockSwapIntertwiningLineSpan_anti F r t φ hs₃
  let : FiniteDimensional ℂ (W φ s) :=
    Module.Finite.of_injective (Submodule.inclusion j) (Submodule.inclusion_injective j)
  let x := compactLeviPoint F r t
  let c (y : K × Q₁) := conj (test (x y))
  let g (w : A → ℂ) (y : K × Q₁) := w (x y) * c y
  have hw (w : W φ s) : Integrable (g w.val) ((dK).prod dM) ∧
      ∀ k : K, Integrable (fun q => g w.val (k, q)) dM := by
    refine Submodule.span_induction (p := fun f _ => Integrable (g f) ((dK).prod dM) ∧
      ∀ k : K, Integrable (fun q => g f (k, q)) dM) ?_ ?_ ?_ ?_ w.property
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      exact ⟨ha₁ z (hs₁.trans_lt hz), ha₂ z (hs₂.trans_lt hz)⟩
    · simp [g]
    · intro v u _ _ hv hu
      simp only [g, Pi.add_apply, add_mul]
      exact ⟨hv.1.add hu.1, fun k => (hv.2 k).add (hu.2 k)⟩
    · intro b v _ hv
      simpa only [g, Pi.smul_apply, smul_eq_mul, mul_assoc] using
        And.intro (hv.1.const_mul b) (fun k => (hv.2 k).const_mul b)
  let L : W φ s →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun w k => ∫ q, g w.val (k, q) ∂dM
      map_add' := fun u v => by
        funext k
        simpa only [g, Submodule.coe_add, Pi.add_apply, add_mul] using
          integral_add ((hw u).2 k) ((hw v).2 k)
      map_smul' := fun b v => by
        funext k
        simp only [g, RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  have hL (w) : AEMeasurable (L w) dK := (hw w).1.integral_prod_left.aemeasurable
  let v (z : ℂ) : W φ s :=
    if hz : s < z.re then ⟨O φ z, blockSwapIntertwiningOperatorOnLine_mem_span F r t hz⟩ else 0
  obtain ⟨b, hb⟩ := exists_aeMeasurable_gramLine_of_finiteDimensional L hL v (cond := cond)
    (fun ℓ => hps _ ℓ fun z hz => by rw [show v z = _ from dite_eq_left hz])
  obtain ⟨b', hb'⟩ := exists_hasUniformBlockSwapRightLineBound F r t rho (by omega) hs hρ hsrc ht hc
  refine ⟨max s (max b b'), fun a ha => ?_⟩
  obtain ⟨hsa, hab⟩ := max_lt_iff.mp ha
  obtain ⟨D, -, hD⟩ := hb' a (max_lt_iff.mp hab).2
  refine hasGramLineInterchange_of_bound _ ?_ hD
  apply (hb a (max_lt_iff.mp hab).1).congr
  refine Eventually.of_forall fun p => ?_
  let z := (a : ℂ) + ((2 * Real.pi * p.2 0 : ℝ) : ℂ) * Complex.I
  have hz : s < z.re := by simpa [z] using hsa
  change L (v z) p.1 = _
  rw [show v z = _ from dite_eq_left hz]
  rfl

end Langlands.Global.GeneralLinearResidual
