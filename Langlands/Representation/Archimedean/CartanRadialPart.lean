import Langlands.Algebra.EnvelopingTwistedTraceReduction
import Langlands.Algebra.HarishChandra.InvariantPolynomialFinite
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection
import Langlands.Analysis.SymmetricGermDifferential
import Langlands.Representation.Archimedean.CartanVermaRadial

/-! # The regular Cartan radial part of central differentiation -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra Langlands.Algebra.UniversalEnveloping SmoothCartesianGerm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)
local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "S" => SymmetricAlgebra ℂ Fℂ
local notation "Test" => ManifoldTestFunction I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

/-- The shifted symbol in slice coordinates for right differentiation by a central element.
The antipode and the negative generator map implement the highest-weight convention. -/
def cartanRadialSymbol (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H) (z : Z) : S :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Fℂ).comp (-e.symm.toLinearMap))
    (B.shiftedProjection ρ (vermaAntipode z.val).unop)

omit [FiniteDimensional ℝ F] [T2Space G] in
/-- Evaluating the slice symbol at a numerator exponent gives the Verma scalar at the
corresponding highest weight. -/
theorem eval_cartanRadialSymbol (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (ρ ν : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H) (z : Z) :
    SymmetricAlgebra.lift (ν.comp e.toLinearMap) (cartanRadialSymbol B ρ e z) =
      highestWeightVermaCentralCharacter hC hX (ν - ρ) z := by
  let z' : Z := ⟨(vermaAntipode z.val).unop, vermaAntipode_unop_mem_center z⟩
  have hlift : (SymmetricAlgebra.lift (ν.comp e.toLinearMap)).comp
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Fℂ).comp (-e.symm.toLinearMap))) =
      SymmetricAlgebra.lift (-ν) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro h
    simp [SymmetricAlgebra.lift_ι_apply]
  change ((SymmetricAlgebra.lift (ν.comp e.toLinearMap)).comp
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Fℂ).comp (-e.symm.toLinearMap))))
    (B.shiftedProjection ρ z'.val) = _
  rw [hlift]
  refine eq_of_sub_mem_vermaIdeal hC hX (-ν + ρ) z'.val
    (B.sub_eval_shiftedProjection_mem hC ρ (-ν) z') ?_
  have hz := antipode_sub_mem_vermaIdeal_centralCharacter hC hX (ν - ρ) z
  rw [show -(ν - ρ) = -ν + ρ by abel] at hz
  exact hz

private theorem contDiff_cartanExponential (ν : Fℂ →ₗ[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun y : F => Complex.exp (ν (1 ⊗ₜ[ℝ] y))) :=
  ((ν.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ F 1)).toContinuousLinearMap.contDiff.cexp

private def denominatorFunction (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) (y : F) : ℂ :=
  Complex.exp (ρ (e (1 ⊗ₜ[ℝ] y))) *
    ∏ i : B.NegativeLetterIndex, (1 - a i * Complex.exp (cartanSliceRootForm B e i (1 ⊗ₜ[ℝ] y)))

omit [T2Space G] in
private theorem contDiffAt_denominatorFunction (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) : ContDiffAt ℝ ∞ (denominatorFunction B ρ e a) 0 :=
  (contDiff_cartanExponential (ρ.comp e.toLinearMap)).contDiffAt.mul (contDiffAt_prod fun i _ =>
    contDiffAt_const.sub (contDiffAt_const.mul
      (contDiff_cartanExponential (cartanSliceRootForm B e i)).contDiffAt))

/-- The local Cartan denominator, including the exponential of the normalizing weight. -/
def cartanSliceDenominator (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) : SmoothCartesianGerm (0 : F) :=
  ofFunction (denominatorFunction B ρ e a) (contDiffAt_denominatorFunction B ρ e a)

omit [T2Space G] in
@[simp]
theorem eval_cartanSliceDenominator (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) :
    eval 0 (cartanSliceDenominator B ρ e a) = ∏ i : B.NegativeLetterIndex, (1 - a i) := by
  simp only [cartanSliceDenominator, denominatorFunction, eval_ofFunction, TensorProduct.tmul_zero,
    map_zero, Complex.exp_zero, one_mul, mul_one]

attribute [local instance 100] LieRing.ofAssociativeRing

private def cartanWordSymbol (hab : IsLieAbelian H) (e : Fℂ ≃ₗ[ℂ] H) :
    UniversalEnvelopingAlgebra ℂ H →ₐ[ℂ] S :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := (SymmetricAlgebra.ι ℂ Fℂ).comp e.symm.toLinearMap
      map_lie' := fun {x y} => by
        rw [hab.trivial x y]
        simp [LieRing.of_associative_ring_bracket, mul_comm] }

omit [FiniteDimensional ℝ F] [T2Space G] in
private theorem cartanWordSymbol_word (hab : IsLieAbelian H) (e : Fℂ ≃ₗ[ℂ] H) (w : List H) :
    cartanWordSymbol hab e (word ℂ H w) = (w.map fun h => SymmetricAlgebra.ι ℂ Fℂ (e.symm h)).prod := by
  simp only [word, map_list_prod, List.map_map, cartanWordSymbol,
    Function.comp_def, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

omit [T2Space G] in
private theorem cartanInclusion_word (w : List H) :
    envelopingInclusion ℂ H (word ℂ H w) = (w.map fun h : H => ι (h : 𝔤ℂ)).prod := by
  simp only [word, map_list_prod, List.map_map, envelopingInclusion,
    Function.comp_def, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

omit [T2Space G] in
private theorem eq_of_filtered_cartan_words {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T₁ T₂ : UniversalEnvelopingAlgebra ℂ H →ₗ[ℂ] V)
    (hword : ∀ w : List H, T₁ (word ℂ H w) = T₂ (word ℂ H w))
    {d : ℕ} {v : UniversalEnvelopingAlgebra ℂ H} (hv : v ∈ degreeFiltration ℂ H d) :
    T₁ v = T₂ v := by
  have h : degreeFiltration ℂ H d ≤ LinearMap.ker (T₁ - T₂) := by
    rw [degreeFiltration_eq_envelopingWordSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, _, rfl⟩
    exact sub_eq_zero.mpr (hword w)
  exact sub_eq_zero.mp (h hv)

omit [T2Space G] in
private theorem exists_cartan_twistedTraceRepresentative (σ : 𝔤ℂ →ₗ[ℂ] 𝔤ℂ)
    (a : Fin B.n → ℂ) (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)
    (hσ : ∀ i, σ (B.b i) = a i • B.b i) (z : U) :
    ∃ (d : ℕ) (v : UniversalEnvelopingAlgebra ℂ H), v ∈ degreeFiltration ℂ H d ∧
      z - envelopingInclusion ℂ H v ∈ twistedTraceRelationsOfEndomorphism ℂ σ := by
  classical
  have hb (i : Fin B.n) : ∃ (m : H) (y : 𝔤ℂ), B.b i - (m : 𝔤ℂ) = y - σ y := by
    by_cases hi : a i = 1
    · exact ⟨⟨B.b i, (B.zero i (ha i hi)).1⟩, 0, by simp⟩
    · refine ⟨0, (1 - a i)⁻¹ • B.b i, ?_⟩
      have h : (1 - a i)⁻¹ - (1 - a i)⁻¹ * a i = 1 := by
        rw [← mul_one_sub, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hi))]
      rw [map_smul, hσ, smul_smul, ← sub_smul, h]
      simp
  choose m y he using hb
  let M := B.b.constr ℂ m
  let Y := B.b.constr ℂ y
  have h : (LinearMap.id - H.incl.toLinearMap.comp M : 𝔤ℂ →ₗ[ℂ] 𝔤ℂ) = Y - σ.comp Y := by
    apply B.b.ext
    intro i
    simpa [M, Y] using he i
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration ℂ 𝔤ℂ z
  obtain ⟨v, hv, hz⟩ := exists_filteredTwistedTraceRepresentative ℂ σ H
    (fun x => ⟨M x, Y x, LinearMap.congr_fun h x⟩) hd
  exact ⟨d, v, hv, hz⟩

omit [T2Space G] in
private theorem kills_twistedTraceRelations_of_basis (σ : 𝔤ℂ →ₗ[ℂ] 𝔤ℂ)
    (a : Fin B.n → ℂ) (hσ : ∀ i, σ (B.b i) = a i • B.b i) (T : U →ₗ[ℂ] ℂ)
    (hT : ∀ i (u : U), T (ι (B.b i) * u) = a i * T (u * ι (B.b i))) :
    twistedTraceRelationsOfEndomorphism ℂ σ ≤ LinearMap.ker T := by
  apply twistedTraceRelationsOfEndomorphism_le_ker ℂ T
  intro x u
  have h : T.comp ((LinearMap.mulRight ℂ u).comp (ι).toLinearMap) =
      T.comp ((LinearMap.mulLeft ℂ u).comp ((ι).toLinearMap.comp σ)) := by
    apply B.b.ext
    intro i
    change T (ι (B.b i) * u) = T (u * ι (σ (B.b i)))
    rw [hσ, map_smul, mul_smul_comm, map_smul, smul_eq_mul, hT]
  exact LinearMap.congr_fun h x

set_option maxHeartbeats 1500000 in
/-- On a translated regular Cartan slice, multiplication by the denominator conjugates
central right differentiation to the constant-coefficient operator with the shifted
symbol. The identity is evaluated at the base point of the slice. -/
theorem rightEnvelopingSliceEvaluation_center_mul_denominator
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (ρ : H →ₗ[ℂ] ℂ)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)
    (hAdH : ∀ h : H, complexGroupAdjoint I b (h : 𝔤ℂ) = h)
    (hAd : ∀ i, complexGroupAdjoint I b (B.b i) = a i • B.b i)
    (f : Test) (hf : IsConjugationInvariantNear (f : G → ℂ) b) (z : Z) :
    let Q := rightEnvelopingSliceEvaluation (fun y => b * χ y) (contMDiff_const.mul hχ) 0 f
    let D := cartanSliceDenominator B ρ e a
    eval 0 (D * Q z.val) =
      eval 0 (symmetricDifferential 0 (cartanRadialSymbol B ρ e z) (D * Q 1)) := by
  classical
  dsimp only
  let σ := complexGroupAdjoint I b
  let tw := adjointEnveloping I b
  let hab := hC.isLieAbelian
  let T := rightEnvelopingEvaluation b f
  let Q := rightEnvelopingSliceEvaluation (fun y => b * χ y) (contMDiff_const.mul hχ) 0 f
  let j := envelopingInclusion ℂ H
  let pH := cartanWordSymbol hab e
  let D := cartanSliceDenominator B ρ e a
  have hneg (i : B.NegativeLetterIndex) : a i ≠ 1 := fun hi => (ne_of_lt i.2) (ha i hi)
  have hD₀ : denominatorFunction B ρ e a 0 ≠ 0 := by
    change eval 0 D ≠ 0
    rw [eval_cartanSliceDenominator]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hneg i).symm
  let hD := contDiffAt_denominatorFunction B ρ e a
  let R := ofFunction (fun y => (denominatorFunction B ρ e a y)⁻¹) (hD.inv hD₀)
  have hDR : D * R = 1 := by
    change ofFunction (fun y => denominatorFunction B ρ e a y *
      (denominatorFunction B ρ e a y)⁻¹) (hD.mul (hD.inv hD₀)) =
      ofFunction (fun _ => 1) contDiffAt_const
    apply ofFunction_eq_iff.mpr
    filter_upwards [hD.continuousAt.eventually (eventually_ne_nhds hD₀)] with y hy
    exact mul_inv_cancel₀ hy
  have hDReval : eval 0 D * eval 0 R = 1 := by rw [← map_mul, hDR, map_one]
  let expG (ν : H →ₗ[ℂ] ℂ) := exponentialGerm 0 (ν.comp e.toLinearMap)
  have hexp₀ (ν : H →ₗ[ℂ] ℂ) : eval 0 (expG ν) = 1 := by simp [expG]
  let geom (ν : H →ₗ[ℂ] ℂ) := geometricExponential ((ν - ρ).comp e.toLinearMap)
    (cartanSliceRootForm B e) (fun i => a i) 1
  have hgeom (ν : H →ₗ[ℂ] ℂ) : R * expG ν =
      ofFunction (geom ν) (contDiffAt_geometricExponential _ _ _ _ hneg) := by
    change ofFunction (fun y => (denominatorFunction B ρ e a y)⁻¹ *
      Complex.exp (ν (e (1 ⊗ₜ[ℝ] y))))
      ((hD.inv hD₀).mul (contDiff_cartanExponential (ν.comp e.toLinearMap)).contDiffAt) = _
    apply ofFunction_eq_iff.mpr
    refine Eventually.of_forall fun y => ?_
    simp only [denominatorFunction, geom, geometricExponential, one_mul, mul_inv_rev,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply, Complex.exp_sub,
      div_eq_mul_inv, Finset.prod_inv_distrib]
    ac_rfl
  have hH (h : H) : tw (ι (h : 𝔤ℂ)) = ι (h : 𝔤ℂ) := by
    rw [show tw = adjointEnveloping I b from rfl, adjointEnveloping,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change ι (σ h) = _
    rw [hAdH]
  have hF (i : Fin B.n) : tw (ι (B.b i)) = a i • ι (B.b i) := by
    rw [show tw = adjointEnveloping I b from rfl, adjointEnveloping,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change ι (σ (B.b i)) = _
    rw [hAd, map_smul]
  let A (ν : H →ₗ[ℂ] ℂ) := B.specializedVermaTrace hab a tw hH hF ha (ν - ρ)
  obtain ⟨d, v, hv, hz⟩ := exists_cartan_twistedTraceRepresentative B σ a ha hAd z.val
  have hT : T z.val = T (j v) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact twistedTraceRelationsOfEndomorphism_le_ker ℂ T
      (harishChandraRadialConjugationTrace b f hf) hz
  have hA (ν : H →ₗ[ℂ] ℂ) : A ν z.val = A ν (j v) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact kills_twistedTraceRelations_of_basis B σ a hAd (A ν)
      (B.specializedVermaTrace_ι_mul hab a tw hH hF ha (ν - ρ)) hz
  have hQc (w : List H) :
      Q ((w.map fun h : H => ι (h : 𝔤ℂ)).prod) = complexDirectionalWord 0 e.symm w (Q 1) := by
    induction w with
    | nil => rfl
    | cons h w ih =>
      change Q (ι (h : 𝔤ℂ) * (w.map fun h : H => ι (h : 𝔤ℂ)).prod) =
        complexDirectional 0 (e.symm h) (complexDirectionalWord 0 e.symm w (Q 1))
      rw [← ih]
      have hident := he (e.symm h)
      rw [e.apply_symm_apply] at hident
      simpa only [hident] using rightEnvelopingSliceEvaluation_directional χ hχ h₀ hadd
        b 0 f (w.map fun h : H => ι (h : 𝔤ℂ)).prod (e.symm h)
  let Δ := (symmetricDifferential (0 : F)).toLinearMap.comp pH.toLinearMap
  have hQv : Q (j v) = Δ v (Q 1) := by
    refine eq_of_filtered_cartan_words (Q.comp j.toLinearMap)
      ((LinearMap.applyₗ (R := ℂ) (Q 1)).comp Δ) (fun w => ?_) hv
    change Q (j (word ℂ H w)) = symmetricDifferential 0 (pH (word ℂ H w)) (Q 1)
    rw [cartanInclusion_word, cartanWordSymbol_word, symmetricDifferential_word, hQc]
  have hAc (ν : H →ₗ[ℂ] ℂ) (w : List H) :
      eval 0 (complexDirectionalWord 0 e.symm w (R * expG ν)) =
        A ν ((w.map fun h : H => ι (h : 𝔤ℂ)).prod) := by
    rw [hgeom]
    simp only [A, B.specializedVermaTrace_cartanWord]
    simpa only [geom, SortedWeightBasis.highestWeightVermaWordValue,
      SortedWeightBasis.highestWeightVermaWordPolynomial, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.apply_symm_apply, cartanSliceRootForm_apply, one_mul] using
      eval_complexDirectionalWord_geometricExponential ((ν - ρ).comp e.toLinearMap)
        (cartanSliceRootForm B e) (fun i => a i) 1 hneg e.symm w
  have hAv (ν : H →ₗ[ℂ] ℂ) : eval 0 (Δ v (R * expG ν)) = A ν (j v) := by
    refine eq_of_filtered_cartan_words
      ((eval (0 : F)).toLinearMap.comp ((LinearMap.applyₗ (R := ℂ) (R * expG ν)).comp Δ))
      ((A ν).comp j.toLinearMap) (fun w => ?_) hv
    change eval 0 (symmetricDifferential 0 (pH (word ℂ H w)) (R * expG ν)) =
      A ν (j (word ℂ H w))
    rw [cartanInclusion_word, cartanWordSymbol_word, symmetricDifferential_word, hAc]
  have hA₁ (ν : H →ₗ[ℂ] ℂ) : A ν 1 = eval 0 R := by
    simpa only [List.map_nil, List.prod_nil, complexDirectionalWord, Module.End.one_apply,
      map_mul, hexp₀, mul_one] using (hAc ν []).symm
  have hAz (ν : H →ₗ[ℂ] ℂ) : A ν z.val =
      highestWeightVermaCentralCharacter hC hX (ν - ρ) z * A ν 1 := by
    exact B.central_value_of_vermaWordValues hC hX hab (ν - ρ) a tw hH hF ha 1 (A ν)
      (B.specializedVermaTrace_ι_mul hab a tw hH hF ha (ν - ρ))
      (fun w => by simpa only [one_mul] using
        B.specializedVermaTrace_cartanWord hab a tw hH hF ha (ν - ρ) w) z
  let p := eval 0 D • pH v
  have hscale (g : SmoothCartesianGerm (0 : F)) :
      eval 0 (symmetricDifferential 0 p g) = eval 0 D * eval 0 (Δ v g) := by
    simp only [p, Δ, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
  obtain ⟨q, hq⟩ := exists_symmetricDifferential_eval_mul_left 0 p R
  have hqSymbol : q = cartanRadialSymbol B ρ e z := by
    apply symmetricAlgebra_eval_ext
    intro μ
    let ν := μ.comp e.symm.toLinearMap
    have hν : ν.comp e.toLinearMap = μ := by
      ext x
      simp [ν]
    rw [← hν, eval_cartanRadialSymbol B hC hX]
    have h := (hq (expG ν)).symm
    change eval 0 (symmetricDifferential 0 q (exponentialGerm 0 (ν.comp e.toLinearMap))) = _ at h
    rw [symmetricDifferential_exponentialGerm, map_smul] at h
    change SymmetricAlgebra.lift (ν.comp e.toLinearMap) q * eval 0 (expG ν) = _ at h
    rw [hexp₀, mul_one, hscale, hAv, ← hA, hAz, hA₁, ← mul_left_comm, hDReval, mul_one] at h
    exact h
  have heval (u : U) : eval 0 (Q u) = T u := by
    change (rightRegularTestEnvelopingAction u f : G → ℂ) (b * χ 0) =
      (rightRegularTestEnvelopingAction u f : G → ℂ) b
    rw [h₀, mul_one]
  change eval 0 (D * Q z.val) = eval 0 (symmetricDifferential 0 (cartanRadialSymbol B ρ e z) (D * Q 1))
  rw [map_mul, heval, hT, ← heval, hQv, ← hscale, ← hqSymbol, ← hq, ← mul_assoc,
    mul_comm R D, hDR, one_mul]

end Langlands.Archimedean
