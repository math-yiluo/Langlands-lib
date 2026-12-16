import Langlands.Global.AdelicLeftFiniteConvolutionApproximation
import Langlands.Global.AdelicLocalFinitenessStatement
import Langlands.HarmonicAnalysis.AlgebraicIntegral
import Langlands.HarmonicAnalysis.AlgebraicIntegrand
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CompactlySupported Topology CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.HarmonicAnalysis
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
variable (K : Subgroup (InfiniteAdelicGroupPoints F G))
local notation "A" => AdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G

/-- Smooth adelic tests with finite left orbit span at infinity. -/
def smoothLeftTests : Submodule ℂ (A → ℂ) where
  carrier := {u | IsLeftFiniteTestFunction F G K u ∧ IsAdelicSmoothFunction F G u}
  zero_mem' := ⟨(leftFiniteTestFunctions K).zero_mem, continuous_const,
    fun _ => Submodule.zero_mem _, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  add_mem' {u v} hu hv := by
    obtain ⟨hu, hu', h₁, J, hj, hw⟩ := hu
    obtain ⟨hv, hv', h₂, L, hl, hz⟩ := hv
    refine ⟨(leftFiniteTestFunctions K).add_mem hu hv, hu'.add hv',
      fun b => Submodule.add_mem _ (h₁ b) (h₂ b), J ⊓ L, hj.inter hl, ?_⟩
    intro a ha g
    change a ∈ J ⊓ L at ha
    simp only [Pi.add_apply, hw a ha.1, hz a ha.2]
  smul_mem' c u hu := by
    obtain ⟨hu, hu', h₁, J, hj, hw⟩ := hu
    refine ⟨(leftFiniteTestFunctions K).smul_mem c hu, continuous_const.smul hu',
      fun b => Submodule.smul_mem _ c (h₁ b), J, hj, ?_⟩
    intro a ha g
    simp only [Pi.smul_apply, hw a ha]

local notation "S" => smoothLeftTests K

theorem smoothLeftTests_iff (u : A → ℂ) :
    u ∈ S ↔ IsLeftFiniteTestFunction F G K u ∧ IsAdelicTestFunction F G u :=
  ⟨fun ⟨hl, hs⟩ => ⟨hl, hs, hl.2.1, hl.2.2.2⟩, fun h => ⟨h.1, h.2.1⟩⟩

private theorem translate_mem (u : S) (b : B) :
    (fun g => u.val (ofFinite F G b * g)) ∈ S := by
  obtain ⟨⟨hc, hs, hf, J, hj, hw⟩, _, h₁, L, hl, hz⟩ := u.property
  have hc' : Continuous (fun g => u.val (ofFinite F G b * g)) := hc.comp (continuous_const.mul continuous_id)
  refine ⟨⟨hc', hs.comp_homeomorph (Homeomorph.mulLeft (ofFinite F G b)), ?_,
    J.comap (MulAut.conj b).toMonoidHom, ?_, ?_⟩, hc', ?_, L, hl, ?_⟩
  · let T : (A → ℂ) →ₗ[ℂ] (A → ℂ) := {
      toFun := fun v g => v (ofFinite F G b * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    let W := Submodule.span ℂ (range fun k : K => fun g : A => u.val (ofInfinite F G k * g))
    let : FiniteDimensional ℂ W := hf
    apply Submodule.finiteDimensional_of_le (S₂ := W.map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext g
    change u.val (ofInfinite F G k * (ofFinite F G b * g)) = _
    simp only [← mul_assoc, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, mul_one, one_mul]
  · exact hj.preimage (show Continuous (fun x => b * x * b⁻¹) by fun_prop)
  · intro a ha g
    have he := hw (b * a * b⁻¹) ha (ofFinite F G b * g)
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using he
  · intro c
    convert h₁ (b * c) using 1
    funext a
    simp only [functionInfiniteSlice, ofFinite_eq_pair, pair_mul, one_mul]
  · intro a ha g
    dsimp only
    rw [← mul_assoc, hz a ha]

private def translated (u : S) (b : B) : S := ⟨_, translate_mem K u b⟩

private theorem translated_locallyConstant (u : S) : IsLocallyConstant (translated K u) := by
  obtain ⟨J, hj, hw⟩ := u.property.1.2.2.2
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ho : IsOpen {y : B | y * x⁻¹ ∈ J} := hj.preimage (continuous_id.mul continuous_const)
  filter_upwards [ho.mem_nhds (show x * x⁻¹ ∈ J by simp)] with y hy
  apply Subtype.ext
  funext g
  change u.val (ofFinite F G y * g) = u.val (ofFinite F G x * g)
  simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hw (y * x⁻¹) hy (ofFinite F G x * g)

variable [LocallyOfFiniteType G.X.hom]
local notation "dg" => (Measure.haar : Measure A)

private def testPairing (φ : A → ℂ) (hφ : Continuous φ) : S →ₗ[ℂ] ℂ where
  toFun u := ∫ g, u.val g * φ g ∂dg
  map_add' u v := by
    have h (w : S) : Integrable (fun g => w.val g * φ g) dg :=
      (w.property.1.1.mul hφ).integrable_of_hasCompactSupport w.property.1.2.1.mul_right
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, integral_add (h u) (h v)]
  map_smul' c u := by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      integral_const_mul]

/-- Insertion at the finite adeles, with the same output test for all
continuous scalar coefficients. The local variable is sent to the inverse
of the desired translation in the test itself. -/
theorem exists_finiteInsert {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasureOnCompacts μX] (j : X → B) (hj : Continuous j)
    (f : X → ℂ) (hf : IsLocallyConstant f) (hs : HasCompactSupport f)
    {u : C_c(A, ℂ)} (hu : IsLeftFiniteTestFunction F G K u) (hu' : IsAdelicTestFunction F G u) :
    ∃ v : C_c(A, ℂ), IsLeftFiniteTestFunction F G K v ∧ IsAdelicTestFunction F G v ∧
      ∀ φ : A → ℂ, Continuous φ → (∫ g, v g * φ g ∂dg) =
        ∫ x, f x * (∫ g, u g * φ (ofFinite F G (j x) * g) ∂dg) ∂μX := by
  let a : S := ⟨u, (smoothLeftTests_iff K _).mpr ⟨hu, hu'⟩⟩
  let w := fun x => f x • translated K a (j x)⁻¹
  have hw : IsLocallyConstant w := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hl := (translated_locallyConstant K a).comp_continuous hj.inv
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hf x,
      (IsLocallyConstant.iff_eventually_eq _).mp hl x] with y hy hz
    exact congrArg₂ (· • ·) hy hz
  have ht : HasCompactSupport w := hs.smul_right
  let W := compactlySupportedSimpleFunc w hw ht
  have hW : W.FinMeasSupp μX := compactlySupportedSimpleFunc_finMeasSupp μX w hw ht
  let v := AlgebraicIntegral.integral μX W
  obtain ⟨hv, hv'⟩ := (smoothLeftTests_iff K _).mp v.property
  refine ⟨⟨⟨v.val, hv.1⟩, hv.2.1⟩, hv, hv', fun φ hφ => ?_⟩
  let T := testPairing K φ hφ
  change T (AlgebraicIntegral.integral μX W) = _
  rw [← AlgebraicIntegral.integral_linearMap W hW T,
    AlgebraicIntegral.integral_eq_bochner _ (hW.map T.map_zero)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change T (f x • translated K a (j x)⁻¹) = _
  rw [map_smul, smul_eq_mul]
  congr 1
  change (∫ g, u (ofFinite F G (j x)⁻¹ * g) * φ g ∂dg) = _
  rw [← integral_mul_left_eq_self (fun g => u (ofFinite F G (j x)⁻¹ * g) * φ g) (ofFinite F G (j x))]
  simp only [map_inv, inv_mul_cancel_left]

end Langlands.KazhdanPatterson.RankTwoMoments
