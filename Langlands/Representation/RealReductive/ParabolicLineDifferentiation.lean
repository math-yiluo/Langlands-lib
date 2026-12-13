import Langlands.Representation.RealReductive.ParabolicLineEstimates
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! # Right derivatives under a nilradical integral -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Langlands.LinearLieGroup

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {d : R.IwasawaCoordinates}
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]

/-- Differentiation along a one-parameter subgroup on the right, with a spherical
majorant uniform for the parameters in a compact interval. -/
theorem hasDerivAt_integral_nilradicalTranslate (hXi : ConstantTermXiEstimateStatement.{u,v})
    (hI : R.IsInnerType) {f f' : R.zeroGroup → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hb : RapidXiDecay d f) (hb' : RapidXiDecay d f')
    (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup)
    (hd : ∀ (g : R.zeroGroup) (s : ℝ),
      HasDerivAt (fun t : ℝ => f (g * ⟨R.exp (t • X), hX t⟩)) (f' (g * ⟨R.exp (s • X), hX s⟩)) s)
    (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ n, f (P.nilradicalTranslate m Y n * ⟨R.exp (s • X), hX s⟩) ∂μN)
      (∫ n, f' (P.nilradicalTranslate m Y n * ⟨R.exp (t • X), hX t⟩) ∂μN) t := by
  obtain ⟨r, _, hr⟩ := P.exists_integrable_line_weight μN hXi d m
  let w (n : P.nilradicalSubgroup) := xiDecayWeight d r (P.nilradicalTranslate m Y n)
  have hi : Integrable w μN := (hr Y).1
  let U := Set.Icc (t-1) (t+1)
  have hU : U ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  let a (s : ℝ) : R.zeroGroup := ⟨R.exp (s • X), hX s⟩
  have hc : Continuous (fun s : ℝ => (a s : G)) :=
    R.continuous_exp.comp (continuous_id.smul continuous_const)
  let q (s : ℝ) (n : P.nilradicalSubgroup) := P.nilradicalTranslate m Y n * a s
  have hq (s : ℝ) : Continuous (q s) := (P.continuous_nilradicalTranslate m Y).mul continuous_const
  have hbound {k : R.zeroGroup → ℂ} (hk : RapidXiDecay d k) :
      ∃ B : ℝ, ∀ n, ∀ s ∈ U, ‖k (q s n)‖ ≤ B * w n := by
    obtain ⟨B, _, hB⟩ := hk.compact_bound hI r (isCompact_singleton (x := (1 : G)))
      ((show IsCompact U from isCompact_Icc).image hc)
    refine ⟨B, fun n s hs => hB (P.nilradicalTranslate m Y n) _ (Set.mem_singleton _)
      (Set.mem_image_of_mem _ hs) ?_⟩
    rw [one_mul]
    rfl
  obtain ⟨B, hB⟩ := hbound hb
  obtain ⟨C, hC⟩ := hbound hb'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μN)
    (F := fun s n => f (q s n)) (F' := fun s n => f' (q s n)) (bound := fun n => C * w n) hU
    (Eventually.of_forall fun s => (hf.comp (hq s)).aestronglyMeasurable)
    ((hi.const_mul B).mono' (hf.comp (hq t)).aestronglyMeasurable
      (Eventually.of_forall fun n => hB n t (mem_of_mem_nhds hU)))
    (hf'.comp (hq t)).aestronglyMeasurable (Eventually.of_forall hC) (hi.const_mul C)
    (Eventually.of_forall fun n s _ => hd _ _)).2

/-- A right translate by a nilradical element can be absorbed in the integration variable. -/
theorem integral_nilradicalTranslate_mul (f : R.zeroGroup → ℂ)
    (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) (a : P.nilradicalSubgroup) :
    (∫ n, f (P.nilradicalTranslate m Y n * ⟨(a : G), P.nilradicalSubgroup_le_zeroGroup a.2⟩) ∂μN) =
    ∫ n, f (P.nilradicalTranslate m Y n) ∂μN := by
  let : SecondCountableTopology P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let := P.isMulRightInvariant_nilradical μN
  let z := (m : P.leviSubgroup) * P.splitPartExp Y
  let b := P.nilradicalLeviConj z a
  rw [← integral_mul_right_eq_self (μ := μN) (fun n => f (P.nilradicalTranslate m Y n)) b]
  apply integral_congr_ae
  refine Eventually.of_forall fun n => congrArg f (Subtype.ext ?_)
  change (n : G) * ((m : P.leviSubgroup) : G) * (P.splitPartExp Y : G) * (a : G) =
    ((n : G) * ((z : G) * (a : G) * (z : G)⁻¹)) * ((m : P.leviSubgroup) : G) * (P.splitPartExp Y : G)
  rw [mul_assoc (n : G), mul_assoc ((n : G) * _)]
  change (n : G) * (z : G) * (a : G) = (n : G) * _ * (z : G)
  group

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
/-- A split right translate shifts the parameter on the affine line. -/
theorem nilradicalTranslate_add_smul (m : P.leviGroup.zeroGroup) (Y H : P.splitZeroPart)
    (n : P.nilradicalSubgroup) (t : ℝ) :
    P.nilradicalTranslate m (Y + t • H) n = P.nilradicalTranslate m Y n *
      ⟨R.exp (t • P.splitLieMap H), P.mem_splitZeroPart.mp H.property t⟩ := by
  apply Subtype.ext
  change (n : G) * ((m : P.leviSubgroup) : G) *
    (P.splitPartExp ((Y : P.splitPart) + t • (H : P.splitPart)) : G) = _
  rw [P.splitPartExp_add, Subgroup.coe_mul, ← mul_assoc]
  rfl

end Langlands.RealReductive.ParabolicPair
