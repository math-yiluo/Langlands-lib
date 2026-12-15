import Langlands.Covering.KazhdanPatterson.KPArchPlaceFactors
import Langlands.Representation.RankinSelberg.TwoBlockLowerFourierMeasure

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)

omit [NumberField K] in
private theorem commute_inclusion (g : A) (x : (M)ˣ) (h : Commute (readPlace P g) x) :
    Commute g (P.mixedInclusion 2 x) := by
  have h' : Commute (g * (P.mixedInclusion 2 (readPlace P g))⁻¹) (P.mixedInclusion 2 x) := by
    cases P with
    | ofIsReal hw => exact realPlaceGLComplement_commute ⟨_, hw⟩ g x
    | ofIsComplex hw => exact complexPlaceGLComplement_commute ⟨_, hw⟩ g x
  simpa only [inv_mul_cancel_right] using h'.mul_left (h.map (P.mixedInclusion 2))

private theorem central_residue (x y : (M)ˣ) : Commute ((project x)⁻¹ * x) y := by
  apply (commute_iff_eq _ _).mpr
  apply Units.ext
  have h : ((project x)⁻¹ * x).val = radius x • (1 : M) := by
    change (radius x • x.inv) * x.val = _
    rw [smul_mul_assoc, x.inv_val]
  rw [Units.val_mul, Units.val_mul y, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem factors_commute (g h : G) : Commute (q g) (p h) := by
  apply (commute_iff_eq _ _).mpr
  apply (e).injective
  rw [map_mul, map_mul]
  simp only [factors, first, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  apply (commute_inclusion P _ _ ?_).eq
  rw [map_mul, map_inv, readPlace_inclusion]
  exact central_residue _ _

theorem p_mul (g h : G) : p (g * h) = p g * p h := by simp [factors, first]

theorem q_mul (g h : G) : q (g * h) = q g * q h := by
  apply mul_left_cancel (a := p (g * h))
  rw [(factors P).mul_eq, p_mul, mul_assoc, ← mul_assoc (p h), (factors_commute P g h).symm.eq,
    mul_assoc (q g), (factors P).mul_eq, ← mul_assoc, (factors P).mul_eq]

theorem p_p (g : G) : p (p g) = p g := by simp [factors, first]

theorem q_p (g : G) : q (p g) = 1 := by
  change (p (p g))⁻¹ * p g = 1
  rw [p_p, inv_mul_cancel]

theorem p_q (g : G) : p (q g) = 1 := by
  have h := p_mul P (p g) (q g)
  rw [(factors P).mul_eq, p_p] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem q_q (g : G) : q (q g) = q g := by
  change (p (q g))⁻¹ * q g = q g
  rw [p_q, inv_one, one_mul]

private theorem continuous_p : Continuous p :=
  (e).symm.continuous.comp (P.contMDiff_mixedInclusion.continuous.comp
    (smooth_project.continuous.comp ((smooth_readPlace P).continuous.comp (e).continuous)))

private theorem continuous_q : Continuous q := (continuous_p P).inv.mul continuous_id

/-- Exchange the complementary factors of two archimedean matrices. -/
def swap (z : G × G) : G × G := (p z.1 * q z.2, p z.2 * q z.1)

theorem swap_swap : Function.Involutive (swap P) := by
  intro z
  simp only [swap, p_mul, q_mul, p_p, p_q, q_p, q_q, one_mul, mul_one, (factors P).mul_eq]

theorem continuous_swap : Continuous (swap P) :=
  (((continuous_p P).comp continuous_fst).mul ((continuous_q P).comp continuous_snd)).prodMk
    (((continuous_p P).comp continuous_snd).mul ((continuous_q P).comp continuous_fst))

/-- The factor exchange as a topological group automorphism. -/
def swapEquiv : (G × G) ≃ₜ* (G × G) where
  toFun := swap P
  invFun := swap P
  left_inv := swap_swap P
  right_inv := swap_swap P
  continuous_toFun := continuous_swap P
  continuous_invFun := continuous_swap P
  map_mul' z w := by
    simp only [swap, Prod.fst_mul, Prod.snd_mul, p_mul, q_mul, Prod.mk_mul_mk, mul_assoc]
    exact Prod.ext (congrArg (p z.1 * ·) ((factors_commute P z.2 w.1).symm.left_comm _))
      (congrArg (p z.2 * ·) ((factors_commute P z.1 w.2).symm.left_comm _))

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace A := (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace

private theorem preserving_of_involution {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] (ν : Measure B) [ν.IsHaarMeasure]
    (T : (B × B) ≃ₜ* (B × B)) (hT : Function.Involutive T) :
    MeasurePreserving T (ν.prod ν) (ν.prod ν) := by
  have h := mulEquivHaarChar_smul_map (ν.prod ν) T
  rw [RankinSelberg.TwoBlockLowerFourier.haarModulus_eq_one_of_involutive _ hT, one_smul] at h
  exact ⟨T.continuous.measurable, h⟩

private theorem sfinite_haar {B : Type*} [Group B] [TopologicalSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    (ν : Measure B) [ν.IsHaarMeasure] : SFinite ν := by infer_instance

theorem measurePreserving_swap : MeasurePreserving (swap P) (μ.prod μ) (μ.prod μ) :=
  preserving_of_involution μ (swapEquiv P) (swap_swap P)

/-- Products of separated integrals are unchanged by exchanging second factors. -/
theorem integral_exchange (a b c d : G → ℂ) :
    (∫ g, a (p g) * b (q g) ∂μ) * (∫ g, c (p g) * d (q g) ∂μ) =
    (∫ g, a (p g) * d (q g) ∂μ) * (∫ g, c (p g) * b (q g) ∂μ) := by
  have : SFinite μ := sfinite_haar μ
  rw [← integral_prod_mul, ← integral_prod_mul]
  rw [← (measurePreserving_swap P μ).integral_comp
    (swapEquiv P).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  simp only [swap, p_mul, q_mul, p_p, p_q, q_p, q_q, one_mul, mul_one]
  ring

end Langlands.KazhdanPatterson.KPArchRadial
