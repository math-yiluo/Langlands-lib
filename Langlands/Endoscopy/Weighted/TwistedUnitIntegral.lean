import Langlands.Endoscopy.TwistedSpace
import Langlands.LinearAlgebra.GMFamilies
import Langlands.LocalField.ResidueNormalization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Twisted weights and the orbital integral of the unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration GMFamily
open scoped Topology

universe u v w s l

section Weight

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)

/-- The exponential family with logarithmic heights, at `λ = iΛ`. -/
def heightFamily (H : Finset E → a) (P : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  Complex.exp (-(Complex.I * (Λ (H P) : ℂ)))

/-- Spectral parameters away from the poles in the family sum. -/
def weightRegular : Set (StrongDual ℝ a) :=
  {Λ | ∀ P ∈ parabolics R a, theta a P Λ ≠ 0}

/-- Value at zero by the regular limit, for heights defining a family. -/
def twistedWeight (H : Finset E → a) : ℂ :=
  Filter.limUnder (𝓝[weightRegular R a] 0) (cM R a (heightFamily a H))

end Weight

section Discriminant

variable (F : Type s) [Field F] {L : Type l} [AddCommGroup L] [Module F L]

/-- The argument is the action of the twisted element on the Lie algebra. -/
def twistedDiscriminant (σ : L ≃ₗ[F] L) : F :=
  let D : Module.End F L := 1 - σ.toLinearMap
  LinearMap.det ((LinearMap.ker D).mapQ (LinearMap.ker D) D (by
    intro x hx
    change D x ∈ LinearMap.ker D
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _))

/-- Square root of the normalized absolute discriminant. -/
def twistedDiscriminantFactor [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (σ : L ≃ₗ[F] L) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (twistedDiscriminant F σ))

end Discriminant

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)

/-- The coset condition on points for a twisted compact open unit. -/
structure TwistedUnit [TopologicalSpace G] where
  K : Subgroup G
  isOpen : IsOpen (K : Set G)
  isCompact : IsCompact (K : Set G)
  origin : X
  normalizes : (fun k => B.left k origin) '' (K : Set G) = B.right origin '' (K : Set G)

/-- Characteristic function of the twisted coset. -/
def TwistedUnit.test [TopologicalSpace G] (U : TwistedUnit B) : X → ℂ :=
  ((fun k => B.left k U.origin) '' (U.K : Set G)).indicator (fun _ => 1)

/-- The integrand descends through the subgroup of connected centralizer
points even when the full stabilizer is larger. -/
def twistedIntegrand (δ : X) (H : Subgroup G) (hH : H ≤ B.centralizer δ)
    (ω : G →* ℂˣ) (hω : ∀ h : H, ω h = 1) (f : X → ℂ) (v : G → ℂ)
    (hv : ∀ h : H, ∀ g, v (h.val * g) = v g) : LeftQuotient H → ℂ :=
  descend H (fun g => f (B.conj g δ) * (ω g : ℂ) * v g) (by
    intro h g
    have hc : B.conj h.val δ = δ := hH h.property
    rw [B.conj_mul, hc, map_mul, hω h, one_mul, hv])

/-- Normalization of the ambient, connected centralizer and quotient
measures, including the compact open mass. -/
structure UnitQuotientMeasures [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (U : TwistedUnit B) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) (dh : Measure H) [dh.IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) : Prop where
  closed : IsClosed (H : Set G)
  ambient : dg.IsHaarMeasure
  centralizer : dh.IsHaarMeasure
  mass : dg (U.K : Set G) = 1
  compatible : IsCompatible H dg dh ν

/-- The group integral before division by the component index. -/
def twistedUnitIntegral (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : Type l} [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] (σ : L ≃ₗ[F] L) [TopologicalSpace G] (U : TwistedUnit B)
    (δ : X) (H : Subgroup G) (hH : H ≤ B.centralizer δ)
    [MeasurableSpace (LeftQuotient H)] (ν : Measure (LeftQuotient H))
    (ω : G →* ℂˣ) (hω : ∀ h : H, ω h = 1)
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (height : G → Finset E → a)
    (hv : ∀ h : H, ∀ g, twistedWeight R a (height (h.val * g)) = twistedWeight R a (height g)) : ℂ :=
  (twistedDiscriminantFactor F σ : ℂ) *
    ∫ q, twistedIntegrand B δ H hH ω hω (U.test B) (fun g => twistedWeight R a (height g)) hv q ∂ν

end Langlands.Endoscopy.Weighted
