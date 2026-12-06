import Langlands.Global.GeneralLinearResidualBlockSwapSphericalCoefficient
import Langlands.Representation.Unramified.TwoBlockSphericalIntegration

/-! # Compact averaging of the Levi slice of a twisted section -/

noncomputable section

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open AdelicBlockParabolic (FullLevi)
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open Automorphic.ContinuousRationalFunctions (evaluate continuous_evaluate)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open FiniteAdelicGL (localIntegral)
open Unramified
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open PrimitiveAdelicHeight (standardCompact)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ} (v : FinitePlace F)

local notation "K" n:max => localIntegral F n v
local notation "E" => CompletionPadic.padicField v
local notation "Kprod" => K (t + 1) × K (r + 1)
local notation "μ" => Measure.prod (localIntegralProbabilityHaar v (t + 1))
  (localIntegralProbabilityHaar v (r + 1))

private local instance : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance (n : ℕ) : MeasurableSpace (K n) := borel _
private local instance (n : ℕ) : BorelSpace (K n) := ⟨rfl⟩
private local instance (n : ℕ) : CompactSpace (K n) :=
  isCompact_iff_compactSpace.mp (FiniteAdelicGL.isCompact_localIntegral F n v)

private theorem determinantNorm_integral_succ {j : ℕ} (k : K (j + 1)) :
    (E).canonicalTopologicalData.determinantNorm (j + 1) k.val = 1 :=
  determinantNorm_eq_one_of_mem_spherical E
    ((SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v j) k.val).mp k.property)

private theorem levFactor_compact_mul (s : ℂ) (b : K (r + 1)) (a : K (t + 1))
    (g₁ : FiniteLocalGL F (r + 1) v) (g₂ : FiniteLocalGL F (t + 1) v) :
    levFactor s (localLevi F r t v (b.val * g₁) (a.val * g₂)) =
      levFactor s (localLevi F r t v g₁ g₂) := by
  simp only [levFactor_localLevi, Shahidi.twoBlockModulus, map_mul,
    determinantNorm_integral_succ v b, determinantNorm_integral_succ v a, one_mul]

variable [CompactSpace (AdeleQuotient F)]

/-- The probability average of the twisted section over a compact Levi inserted to the
right of the base Levi and to the left of the local translation. -/
def compactLeviSectionAverage (φ : AdelicGL F (r + t + 2) → ℂ) (s : ℂ)
    (m : FullLevi F (blockShape r t)) (k : AdelicGL F (r + t + 2))
    (g₁ : FiniteLocalGL F (r + 1) v) (g₂ : FiniteLocalGL F (t + 1) v) : ℂ :=
  ∫ b : Kprod, twisted φ s ((blockShape r t).leviEmbedding (Adeles F)
    (m * localLevi F r t v (b.2.val * g₁) (b.1.val * g₂)) * k) ∂μ

private theorem continuous_cusp_adelicAt {j : ℕ} (T : CuspidalOperatorRealization F j)
    (x : T.Space) (m : AdelicGL F (j + 1)) (g : FiniteLocalGL F (j + 1) v) :
    Continuous (fun b : K (j + 1) => evaluate F (j + 1) (T.realization.toContinuous x)
      (m * adelicAt F (j + 1) v (b.val * g))) :=
  (continuous_evaluate F (j + 1) (T.realization.toContinuous x)).comp
    (continuous_const.mul ((AdelicGL.ofFinite F (j + 1)).continuous.comp
      ((FiniteAdelicGL.localInclusion F (j + 1) v).continuous.comp
        (continuous_subtype_val.mul continuous_const))))

set_option maxHeartbeats 1000000 in
/-- The two compact-averaged spherical coefficients multiply the original twisted Levi
slice, together with the local factor from the parabolic modulus and the height twist. -/
theorem compactLeviSectionAverage_eq
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {S : Finset (FinitePlace F)} {φ : AdelicGL F (r + t + 2) → ℂ}
    (hsph : IsSphericalSectionOutside T T' S φ) (hv : v ∉ S)
    (D : CuspidalSpectralPresentation.{u, uQ} T)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T'))
    (hvD : v ∉ D.exceptional) (hvDd : v ∉ Dd.exceptional)
    {π : (FiniteCompletion F v)ˣ}
    (hπ : IsUniformizingElement (ValuativeRel.valuation (FiniteCompletion F v)) π)
    {q : ℕ} (hq : IsResidueCardinality (F := FiniteCompletion F v) q)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ)
    (hα : Eigenvalues.ofTuple α = D.spectralSystem.eigenvalues v hvD)
    (hβ : Eigenvalues.ofTuple β = Dd.spectralSystem.eigenvalues v hvDd)
    (s : ℂ) (m : FullLevi F (blockShape r t)) {k : AdelicGL F (r + t + 2)}
    (hk : k ∈ standardCompact F (r + t + 2))
    (g₁ : FiniteLocalGL F (r + 1) v) (g₂ : FiniteLocalGL F (t + 1) v) :
    compactLeviSectionAverage v φ s m k g₁ g₂ =
      (levFactor s (localLevi F r t v g₁ g₂) *
        averagedBorelSphericalSection E hπ hq α g₁ *
        averagedBorelSphericalSection E hπ hq β g₂) *
      twisted φ s ((blockShape r t).leviEmbedding (Adeles F) m * k) := by
  obtain ⟨I, c, hslice⟩ := exists_isSliceSum hsph k hk
  let ι := {x : T.Space // RankinSelbergGlobal.IsSphericalOutside F T S x} ×
    {y : (dualRealization T').Space // RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y}
  let A (i : ι) := evaluate F (r + 1) (T.realization.toContinuous i.1.val) (leviFst m)
  let B (i : ι) := evaluate F (t + 1) ((dualRealization T').realization.toContinuous i.2.val) (leviSnd m)
  let f₁ (i : ι) (b : K (r + 1)) := evaluate F (r + 1) (T.realization.toContinuous i.1.val)
    (leviFst m * adelicAt F (r + 1) v (b.val * g₁))
  let f₂ (i : ι) (a : K (t + 1)) := evaluate F (t + 1)
    ((dualRealization T').realization.toContinuous i.2.val)
    (leviSnd m * adelicAt F (t + 1) v (a.val * g₂))
  let C₁ := averagedBorelSphericalSection E hπ hq α g₁
  let C₂ := averagedBorelSphericalSection E hπ hq β g₂
  let L := levFactor s (localLevi F r t v g₁ g₂)
  have i₁ (i : ι) : Integrable (f₁ i) (localIntegralProbabilityHaar v (r + 1)) :=
    (continuous_cusp_adelicAt v T i.1.val (leviFst m) g₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i₂ (i : ι) : Integrable (f₂ i) (localIntegralProbabilityHaar v (t + 1)) :=
    (continuous_cusp_adelicAt v (dualRealization T') i.2.val (leviSnd m) g₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e₁ (i : ι) : (∫ b, f₁ i b ∂localIntegralProbabilityHaar v (r + 1)) = C₁ * A i :=
    averagedCuspidalCoefficient_eq D v hvD hπ hq α hα i.1.val (i.1.property v hv) _ _
  have e₂ (i : ι) : (∫ a, f₂ i a ∂localIntegralProbabilityHaar v (t + 1)) = C₂ * B i :=
    averagedCuspidalCoefficient_eq Dd v hvDd hπ hq β hβ i.2.val (i.2.property v hv) _ _
  let f (i : ι) (a : Kprod) := c i * (f₂ i a.1 * f₁ i a.2)
  have hf (i : ι) : Integrable (f i) μ := ((i₂ i).mul_prod (i₁ i)).const_mul _
  have hpt (a : Kprod) : twisted φ s ((blockShape r t).leviEmbedding (Adeles F)
      (m * localLevi F r t v (a.2.val * g₁) (a.1.val * g₂)) * k) =
        (levFactor s m * L) * ∑ i ∈ I, f i a := by
    let M := localLevi F r t v (a.2.val * g₁) (a.1.val * g₂)
    have hL : levFactor s (m * M) = levFactor s m * L :=
      (levFactor_mul s m M).trans
        (congrArg (levFactor s m * ·) (levFactor_compact_mul v s a.2 a.1 g₁ g₂))
    refine (twisted_levi_mul s hk hslice (m * M)).trans (congrArg₂ (· * ·) hL ?_)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (c i * ·) (mul_comm (f₁ i a.2) (f₂ i a.1))
  have hbase : twisted φ s ((blockShape r t).leviEmbedding (Adeles F) m * k) =
      levFactor s m * ∑ i ∈ I, c i * (A i * B i) := twisted_levi_mul s hk hslice m
  have hterm (i : ι) : (∫ a, f i a ∂μ) = (C₁ * C₂) * (c i * (A i * B i)) := by
    dsimp only [f]
    rw [integral_const_mul, integral_prod_mul, e₁, e₂]
    ring
  calc
    compactLeviSectionAverage v φ s m k g₁ g₂ =
        ∫ a, (levFactor s m * L) * (∑ i ∈ I, f i a) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (levFactor s m * L) * ((C₁ * C₂) * ∑ i ∈ I, c i * (A i * B i)) := by
      rw [integral_const_mul, integral_finsetSum I (fun i _ => hf i)]
      simp_rw [hterm]
      rw [Finset.mul_sum I _ (C₁ * C₂)]
    _ = (L * C₁ * C₂) * (levFactor s m * ∑ i ∈ I, c i * (A i * B i)) := by ring
    _ = _ := congrArg ((L * C₁ * C₂) * ·) hbase.symm

end Langlands.Global.GeneralLinearResidual
