import Langlands.Endoscopy.Weighted.SplittingFaces
import Langlands.Endoscopy.Weighted.StableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating the splitting formula over two sets of places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily Classical MeasureTheory ActionOrbital QuotientIntegration MulAction

universe u v w x y

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite class sum on one block of places. Each class has its own
quotient measure. The density includes the character, discriminant and test
function. The heights are taken before projection to the relative space. -/
structure HeightBlock (a : Submodule ℝ E) where
  C : Type v
  [classes : Fintype C]
  X : C → Type w
  [meas : ∀ c, MeasurableSpace (X c)]
  ν : ∀ c, Measure (X c)
  f : ∀ c, X c → ℂ
  H : ∀ c, X c → Finset E → a

attribute [instance] HeightBlock.classes HeightBlock.meas

namespace HeightBlock

variable {a : Submodule ℝ E} (R : Finset E) (B : HeightBlock.{u,v,w} a) (C : HeightBlock.{u,x,y} a)

/-- Weight before the class density is applied. -/
def hull (H : Finset E → a) : ℝ :=
  projectedWeight (relativeSpace R a) (fun P : parabolics R a => (↑(-H P.val) : E))

/-- The value on a block with heights in the ambient root system. -/
def value : ℂ := ∑ c, ∫ x, (hull R (B.H c x) : ℂ) * B.f c x ∂B.ν c

/-- Keep only chambers above the specified face and project away its Levi space. -/
def faceTerm (L : Submodule ℝ E) (Q : Finset E) (c : B.C) (t : B.X c) : ℂ :=
  (leviFaceWeight R a L (-(B.H c t)) Q : ℂ) * B.f c t

def faceValue (L : Submodule ℝ E) (Q : Finset E) : ℂ :=
  ∑ c, ∫ t, B.faceTerm R L Q c t ∂B.ν c

/-- The integrand for a product class. The two heights are added before
one takes the projected volume. -/
def totalTerm (c : B.C × C.C) (t : B.X c.1 × C.X c.2) : ℂ :=
  (hull R (B.H c.1 t.1 + C.H c.2 t.2) : ℂ) * (B.f c.1 t.1 * C.f c.2 t.2)

def total : ℂ :=
  ∑ c : B.C × C.C, ∫ t, B.totalTerm R C c t ∂(B.ν c.1).prod (C.ν c.2)

/-- Conditions on a single block. No integrability on the product is required. -/
structure Admissible : Prop where
  sfinite (c : B.C) : SFinite (B.ν c)
  positive (c : B.C) (t : B.X c) : B.f c t ≠ 0 → IsPositiveOrthogonalSet R a (-(B.H c t))
  integrable (Q : Finset E) (hQ : Q ∈ faces R a) (c : B.C) :
    Integrable (B.faceTerm R (faceSpace R a Q) Q c) (B.ν c)

variable {R B C}

private def term (D : SplittingFaces R a) (B : HeightBlock.{u,v,w} a) (C : HeightBlock.{u,x,y} a)
    (c : B.C × C.C) (L K : Submodule ℝ E) (t : B.X c.1 × C.X c.2) : ℂ :=
  (dCoeff R a L K : ℂ) * (B.faceTerm R L (D.pair L K).1 c.1 t.1 *
    C.faceTerm R K (D.pair L K).2 c.2 t.2)

private theorem total_eq (D : SplittingFaces R a) (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hB : B.Admissible R) (hC : C.Admissible R) (c : B.C × C.C) :
    B.totalTerm R C c = fun t =>
      ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, term D B C c L K t := by
  funext t
  by_cases h : B.f c.1 t.1 = 0
  · simp [totalTerm, term, faceTerm, h]
  by_cases k : C.f c.2 t.2 = 0
  · simp [totalTerm, term, faceTerm, k]
  unfold totalTerm hull
  rw [D.weight_add hr ha (hB.positive _ _ h) (hC.positive _ _ k), Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold term faceTerm
  ring

private theorem term_integrable (D : SplittingFaces R a) (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hB : B.Admissible R) (hC : C.Admissible R) (c : B.C × C.C)
    (L : Submodule ℝ E) (hL : L ∈ leviSpaces R a) (K : Submodule ℝ E) (hK : K ∈ leviSpaces R a) :
    Integrable (term D B C c L K) ((B.ν c.1).prod (C.ν c.2)) := by
  by_cases hd : dCoeff R a L K = 0
  · unfold term
    simp [hd]
  obtain ⟨hQ, he, hQ', he'⟩ := D.faces hr ha hL hK hd
  have hb := hB.integrable _ hQ c.1
  have hc := hC.integrable _ hQ' c.2
  rw [he] at hb
  rw [he'] at hc
  have := hB.sfinite c.1
  have := hC.sfinite c.2
  exact (hb.mul_prod hc).const_mul _

theorem total_integrable (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hB : B.Admissible R) (hC : C.Admissible R) (c : B.C × C.C) :
    Integrable (B.totalTerm R C c) ((B.ν c.1).prod (C.ν c.2)) := by
  obtain ⟨D⟩ := SplittingFaces.nonempty hr ha
  rw [total_eq D hr ha hB hC c]
  exact integrable_finsetSum _ fun L hL => integrable_finsetSum _ (term_integrable D hr ha hB hC c L hL)

/-- Integrate the pointwise formula over the product of the two quotient
spaces and sum over the independently chosen classes. -/
theorem total_split (D : SplittingFaces R a) (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hB : B.Admissible R) (hC : C.Admissible R) :
    B.total R C = ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) *
      B.faceValue R L (D.pair L K).1 * C.faceValue R K (D.pair L K).2 := by
  unfold total
  simp_rw [total_eq D hr ha hB hC]
  have hi := term_integrable D hr ha hB hC
  calc
    _ = ∑ c : B.C × C.C, ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a,
        ∫ t, term D B C c L K t ∂(B.ν c.1).prod (C.ν c.2) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ (fun L hL => integrable_finsetSum _ (hi c L hL))]
      exact Finset.sum_congr rfl fun L hL => integral_finsetSum _ (hi c L hL)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Fintype.sum_prod_type]
      unfold faceValue
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hB.sfinite i
      have := hC.sfinite j
      unfold term
      rw [integral_const_mul, integral_prod_mul]

section Lie
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (D : LieSumData F) (m : D.Measures) (χ : D.C → ℂ)
    (H : ∀ c, LeftQuotient (stabilizer D.G (D.point c)) → Finset E → a)

/-- The block of one local Lie class sum with specified unprojected heights. -/
def ofLie : HeightBlock a where
  C := D.C
  classes := Fintype.ofFinite _
  X c := LeftQuotient (stabilizer D.G (D.point c))
  ν := m.ν
  H := H
  f c t := χ c * ((lieDiscriminantFactor F (D.point c) : ℂ) *
    orbitFunction D.G (D.point c) (unitTest D.U) t)

/-- Matching the hull at each quotient point recovers the given normalized
Lie class sum with its original quotient measures. -/
theorem ofLie_value (hw : ∀ c t, hull R (H c t) = arthurWeight D.μ (D.Y c t)) :
    (ofLie D m χ H).value R = D.value m χ := by
  unfold value LieSumData.value lieClassSum
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold weightedLieIntegral arthurIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ofLie, arthurIntegrand]
  rw [hw c t]
  ring

end Lie
end HeightBlock
end Langlands.Endoscopy.Weighted
