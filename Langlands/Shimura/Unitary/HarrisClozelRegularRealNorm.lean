import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # The real twisted centralizer along a regular norm fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.ClozelRealPlace

open MeasureTheory Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open AlgebraInvolution

attribute [local instance] complexGroup_borelSpace
attribute [local instance high] quotientMeasurableSpace

variable {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

private theorem commute_of_commute_regularNorm {a : ComplexGroup n} (ha : IsRegular a)
    {x y : MatrixAlgebra n} (hx : Commute x a.val) (hy : Commute y a.val) : Commute x y := by
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra ℂ n (matrixOf a) ha
  have hx' : Commute (x ()) (matrixOf a) := congrFun hx.eq ()
  have hy' : Commute (y ()) (matrixOf a) := congrFun hy.eq ()
  obtain ⟨p, hp⟩ := (hrange (x ())).2 hx'
  obtain ⟨q, hq⟩ := (hrange (y ())).2 hy'
  show x * y = y * x
  funext i
  cases i
  change x () * y () = y () * x ()
  rw [← hp, ← hq]
  exact ((Commute.all p q).map (charpolyRootEvaluation (matrixOf a))).eq

private theorem mem_twistedCentralizerLie_iff (z : ComplexGroup n) (x : MatrixAlgebra n) :
    x ∈ twistedCentralizerLie σ z ↔ σ.twistLinear z x = -x := by
  change x + σ.twistLinear z x = 0 ↔ _
  rw [add_comm, eq_neg_iff_add_eq_zero]

private theorem commute_norm_of_mem_twistedCentralizerLie {z : ComplexGroup n}
    {x : MatrixAlgebra n} (hx : x ∈ twistedCentralizerLie σ z) :
    Commute x (σ.twistedNorm z).val := by
  have h := (mem_twistedCentralizerLie_iff σ z x).mp hx
  have hs : σ.twistLinear z (σ.twistLinear z x) = x := by
    rw [h, _root_.map_neg, h, neg_neg]
  have ht : σ.twistLinear z (σ.twistLinear z x) =
      (σ.twistedNorm z).val * x * ((σ.twistedNorm z)⁻¹ : ComplexGroup n).val := by
    simp only [twistLinear_apply, apply_mul, apply_apply]
    change z.val * (σ (z⁻¹ : ComplexGroup n).val * (x * σ z.val)) * (z⁻¹ : ComplexGroup n).val =
      (z.val * σ (z⁻¹ : ComplexGroup n).val) * x * (σ z.val * (z⁻¹ : ComplexGroup n).val)
    noncomm_ring
  show x * (σ.twistedNorm z).val = (σ.twistedNorm z).val * x
  calc
    _ = ((σ.twistedNorm z).val * x * ((σ.twistedNorm z)⁻¹ : ComplexGroup n).val) *
          (σ.twistedNorm z).val := by rw [← ht, hs]
    _ = _ := by rw [mul_assoc ((σ.twistedNorm z).val * x), Units.inv_mul, mul_one]

/-- The embedded real twisted centralizers of two points with the same regular norm coincide. -/
theorem twistedCentralizer_eq_of_sameRegularNorm {z z' : ComplexGroup n}
    (hr : IsRegular (σ.twistedNorm z)) (hn : σ.twistedNorm z' = σ.twistedNorm z) :
    twistedCentralizer σ.inverseUnits z' = twistedCentralizer σ.inverseUnits z := by
  let t := z' * z⁻¹
  have ht : t * z = z' := inv_mul_cancel_right _ _
  have hfix := (σ.twistedNorm_mul_left_eq_iff z t).mp (ht.symm ▸ hn)
  have hC (a b : ComplexGroup n) (ha : Commute a (σ.twistedNorm z))
      (hb : Commute b (σ.twistedNorm z)) : Commute a b :=
    Commute.units_of_val (commute_of_commute_regularNorm hr ha.units_val hb.units_val)
  simpa only [ht] using σ.twistedCentralizer_mul_left_eq_of_fixed z hC t hfix

private theorem twistedCentralizerLie_le_of_sameRegularNorm {z z' : ComplexGroup n}
    (hr : IsRegular (σ.twistedNorm z)) (hn : σ.twistedNorm z' = σ.twistedNorm z) :
    twistedCentralizerLie σ z ≤ twistedCentralizerLie σ z' := by
  let t := z' * z⁻¹
  have ht : t * z = z' := inv_mul_cancel_right _ _
  have hfix := (σ.twistedNorm_mul_left_eq_iff z t).mp (ht.symm ▸ hn)
  intro x hx
  have hxt := commute_of_commute_regularNorm hr
    (commute_norm_of_mem_twistedCentralizerLie σ hx)
    (σ.commute_twistedNorm_of_twistLinear_eq z t.val hfix)
  have hx' := (mem_twistedCentralizerLie_iff σ z x).mp hx
  rw [mem_twistedCentralizerLie_iff, ← ht]
  calc
    σ.twistLinear (t * z) x = t.val * (σ.twistLinear z x) * (t⁻¹ : ComplexGroup n).val := by
      simp only [twistLinear_apply, mul_inv_rev, Units.val_mul]
      noncomm_ring
    _ = -x := by
      rw [hx', mul_neg, neg_mul, hxt.eq.symm, mul_assoc, Units.mul_inv, mul_one]

/-- The two real centralizer Lie algebras coincide as subspaces of the matrix algebra. -/
theorem twistedCentralizerLie_eq_of_sameRegularNorm {z z' : ComplexGroup n}
    (hr : IsRegular (σ.twistedNorm z)) (hn : σ.twistedNorm z' = σ.twistedNorm z) :
    twistedCentralizerLie σ z' = twistedCentralizerLie σ z := by
  have hr' : IsRegular (σ.twistedNorm z') := hn.symm ▸ hr
  exact le_antisymm (twistedCentralizerLie_le_of_sameRegularNorm σ hr' hn.symm)
    (twistedCentralizerLie_le_of_sameRegularNorm σ hr hn)

namespace OrbitMeasures

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {H H' : Subgroup X} {coord : X → MatrixAlgebra n}
    {V V' : Submodule ℝ (MatrixAlgebra n)} {c : ℝ}

/-- Use the same orbit measures under equality of the embedded group and Lie centralizers. -/
def transport (O : OrbitMeasures μ H coord V c) (hH : H' = H) (hV : V' = V) :
    OrbitMeasures μ H' coord V' c := by
  subst H' V'
  exact O

theorem transport_centralizer (O : OrbitMeasures μ H coord V c) (hH : H' = H) (hV : V' = V) :
    (O.transport hH hV).centralizer = (hH.symm ▸ O.centralizer : Measure H') := by
  subst H' V'
  rfl

theorem transport_quotient (O : OrbitMeasures μ H coord V c) (hH : H' = H) (hV : V' = V) :
    (O.transport hH hV).quotient = (hH.symm ▸ O.quotient : Measure (LeftQuotient H')) := by
  subst H' V'
  rfl

end OrbitMeasures

/-- The elliptic twisted test has equal orbital values on a real regular norm fibre
for any two compatible orbit measures with the same trace density. -/
theorem twistedOrbitalIntegral_eq_of_sameRegularNorm (μ : Measure (ComplexGroup n))
    (φ : ComplexGroup n → ℂ) (hφ : HasEllipticTwistedOrbitalIntegrals σ μ φ)
    {z z' : ComplexGroup n} (hr : IsRegular (σ.twistedNorm z))
    (hn : σ.twistedNorm z' = σ.twistedNorm z) (c : ℝ)
    (O : OrbitMeasures μ (twistedCentralizer σ.inverseUnits z)
      (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ z) c)
    (O' : OrbitMeasures μ (twistedCentralizer σ.inverseUnits z')
      (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ z') c) :
    twistedOrbitalIntegral σ.inverseUnits z O.quotient φ =
      twistedOrbitalIntegral σ.inverseUnits z' O'.quotient φ := by
  by_cases he : IsElliptic (σ.twistedNorm z)
  · exact (hφ z hr).2 he z' (hn.symm ▸ IsConj.refl _) c O O'
  · rw [(hφ z hr).1 he c O, (hφ z' (hn.symm ▸ hr)).1 (hn.symm ▸ he) c O']

end Langlands.Shimura.ClozelRealPlace
