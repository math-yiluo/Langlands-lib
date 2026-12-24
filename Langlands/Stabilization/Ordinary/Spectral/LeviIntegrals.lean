import Langlands.Stabilization.Geometric.LeviExtensionSum
import Langlands.Stabilization.Ordinary.Spectral.UnitaryInduction

/-! Application of the finite Levi rearrangement to spectral integrals. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Stabilization.Geometric
open scoped Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r s

/-- The spectral index of each Levi datum carries its own measure. -/
structure LeviIntegrals (E : Type u) where
  data : LeviExtensionSum.{u,v,w,r} E
  [measurable : ∀ R d, MeasurableSpace (data.Index R d)]
  μ : ∀ R d, Measure (data.Index R d)

namespace LeviIntegrals

attribute [instance] measurable

variable {E : Type u} (D : LeviIntegrals.{u,v,w,r} E)

/-- Insert each entire integral as one value for the orbit count. -/
def integrated : LeviExtensionSum.{u,v,w,0} E where
  Prime := D.data.Prime
  finitePrime := D.data.finitePrime
  primeRatio := D.data.primeRatio
  Star := D.data.Star
  finiteStar := D.data.finiteStar
  ratio := D.data.ratio
  Datum := D.data.Datum
  finiteDatum := D.data.finiteDatum
  weight := D.data.weight
  Extension := D.data.Extension
  finiteExtension := D.data.finiteExtension
  extensionWeight := D.data.extensionWeight
  Index _ _ := Unit
  coeff _ _ _ := 1
  value R d e _ := ∫ φ, D.data.coeff R d φ * D.data.value R d e φ ∂D.μ R d

theorem supported : D.integrated.Supported := by
  intro R d e
  change Set.Finite (α := Unit) _
  exact Set.toFinite _

theorem auxiliary (R : D.data.Star) (d : D.data.Datum R) (e : D.data.Extension R d) :
    D.integrated.auxiliary ⟨R, d, e⟩ =
      ∫ φ, D.data.coeff R d φ * D.data.value R d e φ ∂D.μ R d := by
  simp [LeviExtensionSum.auxiliary, integrated, finsum_eq_sum_of_fintype]

/-- Absolute convergence for each extension separately. -/
def Absolute : Prop :=
  ∀ R d e, Integrable (fun φ => D.data.coeff R d φ * D.data.value R d e φ) (D.μ R d)

abbrev Values := ∀ R d, D.data.Index R d → ℂ

def IntegrableValues (V : D.Values) : Prop :=
  ∀ R d, Integrable (fun φ => D.data.coeff R d φ * V R d φ) (D.μ R d)

def total (V : D.Values) : ℂ :=
  ∑ᶠ R, D.data.ratio R * ∑ᶠ d, D.data.weight R d *
    ∫ φ, D.data.coeff R d φ * V R d φ ∂D.μ R d

theorem total_sub {V W : D.Values} (hv : D.IntegrableValues V) (hw : D.IntegrableValues W) :
    D.total (V - W) = D.total V - D.total W := by
  let := D.data.finiteStar
  let := D.data.finiteDatum
  unfold total
  rw [← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun R => ?_
  rw [← mul_sub, ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  refine congrArg (D.data.ratio R * ·) (finsum_congr fun d => ?_)
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (hv R d) (hw R d), mul_sub]

namespace Absolute

variable {D} (H : D.Absolute)

include H in
theorem integrable : D.IntegrableValues D.data.B := by
  intro R d
  let := D.data.finiteExtension R d
  let := Fintype.ofFinite (D.data.Extension R d)
  simp only [LeviExtensionSum.B, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine integrable_finsetSum _ fun e _ => ?_
  simp_rw [mul_left_comm (D.data.coeff R d _) (D.data.extensionWeight R d e)]
  exact (H R d e).const_mul _

include H in
theorem integral_B (R : D.data.Star) (d : D.data.Datum R) :
    (∫ φ, D.data.coeff R d φ * D.data.B R d φ ∂D.μ R d) = D.integrated.B R d () := by
  let := D.data.finiteExtension R d
  let := Fintype.ofFinite (D.data.Extension R d)
  change _ = ∑ᶠ e : D.data.Extension R d, D.data.extensionWeight R d e *
    ∫ φ, D.data.coeff R d φ * D.data.value R d e φ ∂D.μ R d
  simp only [LeviExtensionSum.B, finsum_eq_sum_of_fintype, Finset.mul_sum,
    mul_left_comm (D.data.coeff R d _) (D.data.extensionWeight R d _)]
  rw [integral_finsetSum _ (fun e _ => (H R d e).const_mul (D.data.extensionWeight R d e))]
  exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _

include H in
theorem rearrange [Finite E] (hL : LeviExtensionSumStatement.{u,v,w,0,s})
    (weight gap : E → ℂ) (J : ∀ e, D.data.Prime e → ℂ)
    (pairs : Nonempty (D.integrated.PairClasses.{u,v,w,0,s} weight J))
    (hgap : ∀ e, gap e = ∑ᶠ j, D.data.primeRatio e j * J e j) :
    (∑ᶠ e, weight e * gap e) = D.total D.data.B := by
  rw [(hL D.integrated weight gap J D.supported pairs hgap).2]
  refine finsum_congr fun R => congrArg (D.data.ratio R * ·) ?_
  refine finsum_congr fun d => congrArg (D.data.weight R d * ·) ?_
  refine Eq.trans ?_ (H.integral_B R d).symm
  change (∑ᶠ k : Unit, (1 : ℂ) * D.integrated.B R d k) = _
  exact (finsum_unique (fun k : Unit => (1 : ℂ) * D.integrated.B R d k)).trans (one_mul _)

end Absolute
end LeviIntegrals

namespace InvariantInduction.Diagram.Series

universe a b c z
variable {F : Type} [Field F] [NumberField F] {ι : Type z} {A : Diagram.{a,b,c,z} F ι}

/-- The induction at each lower group is used on matching tests. The
geometric orbit count only sees the resulting integrals. -/
theorem proper_integral (B : A.Series) (i : ι) (t : ℝ≥0) (x : (A.site i).Test)
    (R : ∀ e, (A.link i e).Rows) (h : B.LowerNull i t)
    (y : ∀ e, (A.site (A.next i e)).Test) (hy : ∀ e, (A.link i e).Matches x (y e))
    (D : LeviIntegrals.{0,v,w,r} (A.site i).Proper) (H : D.Absolute)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s}) (J : ∀ e, D.data.Prime e → ℂ)
    (pairs : Nonempty (D.integrated.PairClasses.{0,v,w,0,s} (A.site i).weight J))
    (hgap : ∀ e, B.stable (A.next i e) (A.link i e).target_quasi (t + (A.link i e).shift)
      (y e) = ∑ᶠ j, D.data.primeRatio e j * J e j) :
    B.proper i t x = D.total D.data.B := by
  let := A.finite F (A.site i).S (A.site i).level.V (A.site i).admissible (A.site i).dense
  rw [B.proper_match i t x R h y hy]
  refine Eq.trans ?_ (H.rearrange hL _ _ J pairs hgap)
  exact (finsum_eq_finsetSum_of_support_subset _ (s := (A.site i).classes A.finite)
    (fun {_} _ => Site.mem_classes _ _ _)).symm

end InvariantInduction.Diagram.Series
end Langlands.Stabilization.Ordinary.Spectral
