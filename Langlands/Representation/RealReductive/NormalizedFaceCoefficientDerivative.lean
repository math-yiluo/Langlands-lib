import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.SplitLineCoefficientDerivative

/-! # Derivatives of normalized face samples on a complementary split line -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- In a normalized face sample, varying the zero Levi variable on a complementary split
line differentiates the source vector. A fixed right compact factor can be included in that
vector using the maximal compact action on the Harish-Chandra space. -/
def NormalizedFaceCoefficientDerivativeStatement : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (y : harishChandraSpace R π.toFrechet) (k : R.maximalCompact) (H : P.splitPart)
    (T Y : P₀.splitPart) (m : ℝ → P.zeroLeviSubgroup) (s : Set ℝ),
    IsOpen s → (∀ t ∈ s, (m t : G) = (P₀.splitPartExp (T + t • Y) : G)) →
    let X := Submodule.inclusion P₀.splitPart_le Y
    let dy := harishChandraRealDerivative R π.toFrechet X y
    let sample (z : harishChandraSpace R π.toFrechet) (r t : ℝ) :=
      normalizedFaceValue (fun g => ⟪x, π.action g z.val⟫_ℂ) (k, m t, 1) H r
    (∀ r, ContinuousOn (sample dy r) s) ∧
      ∀ r t, t ∈ s → HasDerivAt (sample y r) (sample dy r t) t

theorem normalizedFaceCoefficientDerivative :
    NormalizedFaceCoefficientDerivativeStatement (P₀ := P₀) (P := P) := by
  intro π x y k H T Y m s hs hm X dy sample
  have hdiff (z : harishChandraSpace R π.toFrechet) (r t : ℝ) (ht : t ∈ s) :
      HasDerivAt (sample z r)
        (sample (harishChandraRealDerivative R π.toFrechet X z) r t) t := by
    let g : G := (k : G) * P.splitPartExp (r • H)
    let c : ℂ := Complex.exp (↑(P.rho H * r) : ℂ)
    have heq (z' : harishChandraSpace R π.toFrechet) (p : ℝ) (hp : p ∈ s) :
        sample z' r p = c * ⟪x, π.action (g * P₀.splitPartExp (T + p • Y)) z'.val⟫_ℂ := by
      simp only [sample, normalizedFaceValue, Subgroup.coe_one, mul_one, hm p hp, c, g]
    rw [heq _ t ht]
    refine ((splitLineCoefficientDerivative P₀ π g T Y x z t).const_mul c)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds ht] with p hp using heq z p hp
  exact ⟨fun r t ht => (hdiff dy r t ht).continuousAt.continuousWithinAt, hdiff y⟩

end Langlands.RealReductive.CoefficientExpansion
