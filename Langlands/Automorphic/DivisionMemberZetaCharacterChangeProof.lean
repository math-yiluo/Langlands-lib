import Langlands.Automorphic.DivisionMemberZetaCharacterChangeStatement
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.HarmonicAnalysis.PadicAdditiveCharacterSelfDuality
import Langlands.HarmonicAnalysis.PadicLinearHaarScaling
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.RankinSelberg.LaurentTransport
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Change of additive character for the local zeta integrals of a summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.RankinSelberg

private theorem scalar_action_of_central {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : Representation ℂ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {W : Submodule ℂ V}
    (hW : Langlands.Analysis.IsIrreducibleSubrepresentation ρ W)
    (a : G) (ha : ∀ g, Commute a g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ W, ρ a x = c • x := by
  let R : G →* (V →L[ℂ] V) :=
    { toFun := Langlands.Analysis.isometricOperator ρ hρ
      map_one' := ContinuousLinearMap.ext fun v => by
        change ρ 1 v = v
        rw [map_one]
        rfl
      map_mul' := fun g g' => ContinuousLinearMap.ext fun v => by
        change ρ (g * g') v = ρ g (ρ g' v)
        rw [map_mul]
        rfl }
  let U := Langlands.Archimedean.invariantSubmoduleRepresentation R W
    (fun g v => hW.2.2.1 g v v.property)
  let : CompleteSpace W := hW.1.completeSpace_coe
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW.2.1
  have hirr : Langlands.Archimedean.IsTopologicallyIrreducible U :=
    ⟨⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩,
      fun W' hW' hWi => Langlands.Analysis.eq_bot_or_eq_top_of_isIrreducibleSubrepresentation
        ρ hW U (fun _ _ => rfl) W' hW' hWi⟩
  have hU (g : G) (x y : W) : inner ℂ (U g x) (U g y) = inner ℂ x y :=
    (⟨ρ g, hρ g⟩ : V →ₗᵢ[ℂ] V).inner_map_map (x : V) (y : V)
  obtain ⟨c, hc⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute
    U hU hirr (U a) (fun g => (ha g).map U)
  have hscalar (x : V) (hx : x ∈ W) : ρ a x = c • x := by
    have h := congrArg (fun L : W →L[ℂ] W => ((L ⟨x, hx⟩ : W) : V)) hc
    exact h
  refine ⟨c, ?_, hscalar⟩
  intro hc0
  exact hv0 (norm_eq_zero.mp (by simpa [hscalar v hv, hc0] using (hρ a v).symm))

set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance zetaCharacterUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance zetaCharacterUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

section Member

variable {E A : Type} [Field E] [NumberField E] [Ring A] [Algebra E A] [FiniteDimensional E A]
  (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
  (w : Langlands.Global.FinitePlace E)

local notation "G'" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "L2" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')
local notation "rho" =>
  RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'
local notation "F" => FiniteCompletion E w
local notation "B" => FiniteCompletion E w ⊗[E] A

private def placeUnitInsertion : Bˣ →* AdelicGroupPoints E G' :=
  (AdelicGroupPoints.ofPlace E G' (.inr w)).comp (placeUnitChart w).symm.toMonoidHom

private theorem placeUnitInsertion_algebraMap_commutes (a : Fˣ) (g : AdelicGroupPoints E G') :
    Commute (placeUnitInsertion w (Units.map (algebraMap F B).toMonoidHom a)) g := by
  classical
  let aB := Units.map (algebraMap F B).toMonoidHom a
  change placeUnitInsertion w aB * g = g * placeUnitInsertion w aB
  apply AdelicGroupPoints.ext_atPlace E G'
  intro j
  simp only [map_mul]
  by_cases hj : j = .inr w
  · subst j
    simp only [placeUnitInsertion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      AdelicGroupPoints.atPlace_ofPlace_same]
    apply (placeUnitChart w).injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    apply Units.ext
    exact Algebra.commutes (a : F) _
  · simp [placeUnitInsertion, AdelicGroupPoints.atPlace_ofPlace_of_ne E G' _ j hj]

set_option maxHeartbeats 1500000 in
private theorem memberCoefficients_scalar_mul {T : Submodule ℂ L2}
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation rho T) (a : Fˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f ∈ memberCoefficients hG' w T, ∀ x : B,
      f (x * algebraMap F B (a : F)) = c * f x := by
  classical
  let aB := Units.map (algebraMap F B).toMonoidHom a
  have hρ (g : AdelicGroupPoints E G') (v : L2) : ‖rho g v‖ = ‖v‖ :=
    (RestrictionSplitCentre.rationalQuotientL2RightTranslate E G' _
      (RestrictionSplitCentre.canonicalMeasure_rightInvariant E G'
        centralSplitTorusCharacter hG') g).norm_map v
  obtain ⟨c, hc, hscalar⟩ := scalar_action_of_central rho hρ hT
    (placeUnitInsertion w aB) (placeUnitInsertion_algebraMap_commutes w a)
  let action : Bˣ →* (L2 →ₗ[ℂ] L2) := (rho).comp (placeUnitInsertion w)
  have hact (u : Bˣ) (z : L2) (hz : z ∈ T) : action (u * aB) z = c • action u z := by
    rw [map_mul, Module.End.mul_apply]
    have h : action aB z = c • z := hscalar z hz
    rw [h, map_smul]
  refine ⟨c, hc, ?_⟩
  intro f hf x
  obtain ⟨y, _, z, hz, _, _, rfl⟩ := hf
  change placeCoefficient hG' w y z (x * (aB : B)) = c * placeCoefficient hG' w y z x
  by_cases hx : IsUnit x
  · have hxa := hx.mul aB.isUnit
    have he : hxa.unit = hx.unit * aB := Units.ext (by simp)
    rw [placeCoefficient, dite_eq_left hxa, placeCoefficient, dite_eq_left hx, he]
    change inner ℂ y (action (hx.unit * aB) z) = c * inner ℂ y (action hx.unit z)
    rw [hact _ z hz, inner_smul_right]
  · have hxa : ¬ IsUnit (x * (aB : B)) := fun h =>
      hx (by simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        using h.mul aB⁻¹.isUnit)
    rw [placeCoefficient, dite_eq_right hxa, placeCoefficient, dite_eq_right hx, mul_zero]

end Member

section LocalCalculation

variable {p : ℕ} [Fact p.Prime] (K : PadicField p) (N : K.TopologicalData)
  {C : Type} [Ring C] [Algebra K.Carrier C] [FiniteDimensional K.Carrier C]

omit [FiniteDimensional K.Carrier C] in
private theorem mulLeft_smul (a : K.Carrier) (x : C) :
    LinearMap.mulLeft K.Carrier (a • x) = a • LinearMap.mulLeft K.Carrier x :=
  LinearMap.ext fun y => smul_mul_assoc a x y

private theorem reducedNormPower_smul {n : ℕ} (hn : n ≠ 0)
    (hrank : Module.finrank K.Carrier C = n ^ 2)
    (a : K.Carrier) (x : C) (s : ℂ) :
    reducedNormPower N.normalizedAbs n (a • x) s =
      (N.normalizedAbs a : ℂ) ^ ((n : ℂ) * s) * reducedNormPower N.normalizedAbs n x s := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnonneg := N.normalizedAbs_nonneg a
  let d := LinearMap.det (LinearMap.mulLeft K.Carrier x)
  unfold reducedNormPower
  rw [mulLeft_smul K, LinearMap.det_smul, hrank]
  change ((N.normalizedAbs (a ^ (n ^ 2) * d) : ℝ) : ℂ) ^ (s / n) = _
  rw [N.normalizedAbs_mul, ← N.normalizedAbsHom_coe (a ^ (n ^ 2)),
    map_pow, NNReal.coe_pow, N.normalizedAbsHom_coe, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (pow_nonneg hnonneg _) (N.normalizedAbs_nonneg d),
    Complex.ofReal_pow]
  congr 1
  have harg := Complex.arg_ofReal_of_nonneg hnonneg
  rw [← Complex.cpow_nat_mul'
    (by simpa only [harg, mul_zero] using neg_lt_zero.mpr Real.pi_pos)
    (by simpa only [harg, mul_zero] using Real.pi_pos.le)]
  congr 1
  push_cast
  field_simp

omit [FiniteDimensional K.Carrier C] in
private theorem reducedTraceOf_smul (n : ℕ) (a : K.Carrier) (x : C) :
    reducedTraceOf n (a • x) = a * reducedTraceOf n x := by
  rw [reducedTraceOf, mulLeft_smul K, map_smul, smul_eq_mul, reducedTraceOf]
  ring

private theorem norm_spectral_power {a : K.Carrier} (ha : a ≠ 0) (n : ℕ) (s : ℂ) :
    (N.normalizedAbs a : ℂ) ^ ((n : ℂ) * s) =
      spectralPoint N.residueCardinality s ^ ((n : ℤ) * N.ord a) := by
  rw [N.normalizedAbs_of_ne_zero ha, Complex.ofReal_zpow, Complex.ofReal_natCast,
    ← Complex.cpow_int_mul'
      (by simpa only [Complex.natCast_arg, mul_zero] using neg_lt_zero.mpr Real.pi_pos)
      (by simpa only [Complex.natCast_arg, mul_zero] using Real.pi_pos.le),
    spectralPoint, ← Complex.cpow_mul_int]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
private theorem hasShiftedSimpleZetaValue_changeCharacter
    [TopologicalSpace K.Carrier] [MeasurableSpace C] {n : ℕ} (hn : n ≠ 0)
    (hrank : Module.finrank K.Carrier C = n ^ 2)
    {ψ ψ' : UnitaryAdditiveCharacter K.Carrier} (a : K.Carrierˣ)
    (hψ : ∀ x, ψ'.complex x = ψ.complex ((a : K.Carrier) * x))
    (e : C ≃ᵐ C) (he : ∀ x, e x = (a : K.Carrier) • x)
    {meas : Measure C} (j : ℝ≥0)
    (hmap : Measure.map e meas = j • meas)
    (hj : (j : ℝ) = N.normalizedAbs ((a⁻¹ : K.Carrierˣ) : K.Carrier) ^ (n ^ 2))
    {Φ f : C → ℂ} {c : ℂ}
    (hf : ∀ x : C, f (x * algebraMap K.Carrier C (a : K.Carrier)) = c * f x)
    {R' : RatFunc ℂ}
    (hR' : HasShiftedSimpleZetaValue N.residueCardinality N.normalizedAbs n meas
      (simpleFourier ψ n meas Φ) (fun x => f (Ring.inverse x)) R') :
    HasShiftedSimpleZetaValue N.residueCardinality N.normalizedAbs n meas
      (simpleFourier ψ' n meas Φ) (fun x => f (Ring.inverse x))
      (RatFunc.C (c * (N.normalizedAbs ((a⁻¹ : K.Carrierˣ) : K.Carrier) : ℂ) ^
        ((n : ℂ) * simpleZetaShift n)) *
        (RatFunc.X : RatFunc ℂ) ^ ((n : ℤ) * N.ord ((a⁻¹ : K.Carrierˣ) : K.Carrier)) * R') := by
  let ai : K.Carrier := (a⁻¹ : K.Carrierˣ)
  let b : ℂ := (N.normalizedAbs ai : ℝ)
  let m : ℤ := (n : ℤ) * N.ord ai
  let d : ℂ := c * b ^ ((n : ℂ) * simpleZetaShift n)
  have hFourier (y : C) : simpleFourier ψ' n meas Φ y = simpleFourier ψ n meas Φ (e y) := by
    simp only [simpleFourier, hψ, he, smul_mul_assoc, reducedTraceOf_smul]
  have heinverse (z : C) : e.symm z = ai • z := by
    apply e.injective
    rw [e.apply_symm_apply, he, smul_smul]
    simp [ai]
  have hcoeff (z : C) : f (Ring.inverse (e.symm z)) = c * f (Ring.inverse z) := by
    rw [heinverse, Algebra.smul_def]
    let u : Cˣ := Units.map (algebraMap K.Carrier C).toMonoidHom a
    change f (Ring.inverse ((u⁻¹ : Cˣ).val * z)) = _
    rw [Ring.inverse_mul (.inl u⁻¹.isUnit), Ring.inverse_unit, inv_inv]
    exact hf _
  let I₀ (s : ℂ) := simpleZetaIntegrand N.normalizedAbs n (simpleFourier ψ n meas Φ)
    (fun x => f (Ring.inverse x)) (s + simpleZetaShift n)
  let I₁ (s : ℂ) := simpleZetaIntegrand N.normalizedAbs n (simpleFourier ψ' n meas Φ)
    (fun x => f (Ring.inverse x)) (s + simpleZetaShift n)
  let k (s : ℂ) := c * b ^ ((n : ℂ) * (s + simpleZetaShift n - n))
  have hI (s : ℂ) : I₁ s ∘ e.symm = fun z => k s * I₀ s z := by
    funext z
    simp only [Function.comp_apply, I₀, I₁, simpleZetaIntegrand, hFourier, e.apply_symm_apply, hcoeff]
    rw [heinverse, reducedNormPower_smul K N hn hrank]
    dsimp only [k, b]
    ring
  have hkb (s : ℂ) : ((j : ℝ) : ℂ) * k s = d * spectralPoint N.residueCardinality s ^ m := by
    have hb0 : b ≠ 0 := Complex.ofReal_ne_zero.mpr (N.normalizedAbs_pos
      (show ai ≠ 0 from (a⁻¹ : K.Carrierˣ).ne_zero)).ne'
    have hjb : ((j : ℝ) : ℂ) = b ^ (n ^ 2) := by rw [hj, Complex.ofReal_pow]
    change ((j : ℝ) : ℂ) * (c * b ^ ((n : ℂ) * (s + simpleZetaShift n - n))) = _
    rw [hjb, ← Complex.cpow_natCast b (n ^ 2), mul_left_comm _ c, ← Complex.cpow_add _ _ hb0]
    have he : ((n ^ 2 : ℕ) : ℂ) + (n : ℂ) * (s + simpleZetaShift n - n) =
        (n : ℂ) * simpleZetaShift n + (n : ℂ) * s := by push_cast; ring
    rw [he, Complex.cpow_add _ _ hb0, norm_spectral_power K N
      (show ai ≠ 0 from (a⁻¹ : K.Carrierˣ).ne_zero) n s, ← mul_assoc]
  have hIcomp (s : ℂ) : I₁ s = (fun z => k s * I₀ s z) ∘ e := by
    funext x
    have hx := congrFun (hI s) (e x)
    simpa only [Function.comp_apply, e.symm_apply_apply] using hx
  obtain ⟨⟨threshold, hIntegrable⟩, hContinue⟩ := hR'
  refine ⟨⟨threshold, fun s hs => ?_⟩, ?_⟩
  · change Integrable (I₁ s) meas
    rw [hIcomp, ← integrable_map_equiv e, hmap]
    exact ((hIntegrable s hs).const_mul (k s)).smul_measure_nnreal
  have hIntegral (s : ℂ) :
      (∫ x, I₁ s x ∂meas) = d * spectralPoint N.residueCardinality s ^ m *
        ∫ x, I₀ s x ∂meas := by
    calc
      _ = ∫ z, k s * I₀ s z ∂Measure.map e meas := by
        rw [integral_map_equiv, hIcomp]
        rfl
      _ = _ := by
        rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
          integral_const_mul, ← mul_assoc, hkb]
  change HasRationalContinuation N.residueCardinality (fun s => ∫ x, I₁ s x ∂meas) _
  simp_rw [hIntegral]
  exact hContinue.monomial_mul (Nat.zero_lt_of_lt N.residueCardinality_gt_one) d m

end LocalCalculation

set_option maxHeartbeats 1500000 in
/-- The change of additive character multiplies the dual continuation by the central
scalar of the summand times a common spectral monomial and a fixed normalization factor. -/
theorem divisionMemberZetaCharacterChange : DivisionMemberZetaCharacterChangeStatement := by
  intro E _ _ r A _ _ _ _ hrank _ hG' w ψ ψ'
  let K := CompletionPadic.padicField w
  let N := CompletionPadic.topologicalData w
  let F := FiniteCompletion E w
  let C := F ⊗[E] A
  let n := r + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero r
  have hrank' : Module.finrank F C = n ^ 2 := Module.finrank_baseChange.trans hrank
  let : ValuativeRel F := N.valuativeRel
  let : IsNonarchimedeanLocalField F := N.localField
  obtain ⟨a, ha⟩ := padicAdditiveSelfDuality _ K N ψ ψ'.complex
    (isLocallyConstant_of_continuous_addChar ψ'.complex ψ'.continuous_complex)
  have ha0 : a ≠ 0 := by
    intro h
    apply ψ'.complex_ne_one
    ext x
    simpa [h] using ha x
  let u := Units.mk0 a ha0
  let m : ℤ := (n : ℤ) * N.ord ((u⁻¹ : Fˣ) : F)
  refine ⟨(RatFunc.X : RatFunc ℂ) ^ m, zpow_ne_zero _ RatFunc.X_ne_zero, ?_⟩
  intro T hT meas hHaar R R' hpair
  let : TopologicalSpace C := moduleTopology F C
  let : IsModuleTopology F C := ⟨rfl⟩
  let : IsTopologicalAddGroup C := IsModuleTopology.isTopologicalAddGroup F C
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let : meas.IsAddHaarMeasure := hHaar
  let L : C ≃ₗ[F] C := LinearEquiv.smulOfUnit u
  let e : C ≃ₜ C :=
    { toEquiv := L.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap L.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap L.symm.toLinearMap }
  have he (x : C) : e x = a • x := rfl
  have hL : L.toLinearMap = a • LinearMap.id := LinearMap.ext fun _ => rfl
  have hdet : L.toLinearMap.det = a ^ (n ^ 2) := by
    rw [hL, LinearMap.det_smul, hrank', LinearMap.det_id, mul_one]
  let j : ℝ≥0 := (N.normalizedAbsHom (a ^ (n ^ 2)))⁻¹
  have hmap : Measure.map e.toMeasurableEquiv meas = j • meas := by
    have hmodule : @IsModuleTopology F K.canonicalTopologicalData.topology C _ _
        (inferInstance : TopologicalSpace C) := by
      rw [← CompletionPadic.completion_topology_eq w]
      exact ‹IsModuleTopology F C›
    have hdet0 : L.toLinearMap.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ ha0
    have hmap := padicLinearHaarScaling K (W := C) meas L.toLinearMap
      hdet0
    rw [hdet, ← N.normalizedAbsHom_eq K.canonicalTopologicalData] at hmap
    exact hmap
  have hj : (j : ℝ) = N.normalizedAbs ((u⁻¹ : Fˣ) : F) ^ (n ^ 2) := by
    change (((N.normalizedAbsHom (a ^ (n ^ 2)))⁻¹ : ℝ≥0) : ℝ) =
      N.normalizedAbs a⁻¹ ^ (n ^ 2)
    rw [map_pow, ← inv_pow, ← map_inv₀, NNReal.coe_pow, N.normalizedAbsHom_coe]
  obtain ⟨c, hc, hcoeff⟩ := memberCoefficients_scalar_mul hG' w hT u
  obtain ⟨Φ, f, hf, hR, hR'⟩ := hpair
  let d : ℂ := c * (N.normalizedAbs ((u⁻¹ : Fˣ) : F) : ℂ) ^ ((n : ℂ) * simpleZetaShift n)
  have hd : d ≠ 0 := mul_ne_zero hc (Complex.cpow_ne_zero_iff.mpr (Or.inl
    (Complex.ofReal_ne_zero.mpr (N.normalizedAbs_pos (u⁻¹ : Fˣ).ne_zero).ne')))
  refine ⟨d, hd, Φ, f, hf, hR, ?_⟩
  exact hasShiftedSimpleZetaValue_changeCharacter K N hn hrank' u ha e.toMeasurableEquiv
    he j hmap hj (hcoeff f hf) hR'

end Langlands.Automorphic.DivisionHeckeClass
