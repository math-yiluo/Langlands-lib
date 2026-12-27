import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction
import Langlands.HarmonicAnalysis.SmoothWeakIntegral

/-! # Standard intertwining integrals on fixed spaces in a twisted Levi chart -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w r t

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (τ : TemperedOmega.{u} M)
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']

/-- The same embedded Levi and Levi space, with a common compact picture. -/
def CommonLevi : Prop :=
  L.L.levi ≫ L.L.incl = Q.L.levi ≫ Q.L.incl ∧ L.L.chart.j = Q.L.chart.j ∧
    L.L.chart.K = Q.L.chart.K

/-- The Iwasawa height is zero on `K N`, so the compact identification preserves
right `N`-invariance. This also allows a compact subgroup that is not open. -/
def FlatLevel (N : OpenSubgroup (rationalPoints X.G)) : Prop :=
  ∀ (k : L.L.chart.K) (n : N) (m : rationalPoints M.G)
    (u : L.L.chart.U) (k' : L.L.chart.K), k.val * n.val = L.L.chart.i m * u.val * k'.val →
      (Weighted.twistedHeight M.α).height m = 0

/-- A linear parametrization of the full fixed space at a common level. -/
def FixedBlock (N : OpenSubgroup (rationalPoints X.G)) (i : H →ₗ[ℂ] sections L e τ 0) : Prop :=
  Function.Injective i ∧ ∀ f : sections L e τ 0,
    f ∈ LinearMap.range i ↔ ∀ x (n : N), f.val (x * n.val) = f.val x

/-- A left quotient with a Haar measure on the intersection and the Weil measure
induced from the specified Haar measure on the target radical. -/
abbrev RadicalMeasure := OrbitMeasure Q.L.chart.du (L.L.chart.U.subgroupOf Q.L.chart.U)

/-- Complex unramified characters through the twisted Levi height. -/
abbrev ComplexTwist (Λ : AddSubgroup E) := Multiplicative Λ →* ℂˣ

def twistValues (z : ComplexTwist Λ) (x : Λ) : ℂ := z (Multiplicative.ofAdd x)

/-- For `f` in the compact picture, use the extension with twist `z` at `u'k`
and integrate on `(U ∩ U') ∖ U'`. The resulting values on `K` determine the target. -/
def StandardIntegral (m : RadicalMeasure L Q)
    (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0)
    (z : ComplexTwist Λ) (A : H →L[ℂ] H') : Prop :=
  ∀ (v : H) (k : Q.L.chart.K),
    ∃ f : LeftQuotient (L.L.chart.U.subgroupOf Q.L.chart.U) → τ.π,
      (∀ (u' : Q.L.chart.U) (b : rationalPoints M.G) (u : L.L.chart.U) (k' : L.L.chart.K),
        u'.val * k.val = L.L.chart.i b * u.val * k'.val →
        f (leftQuotientMap _ u') = twistValues z (e ((Weighted.twistedHeight M.α).height b)) •
          (i v).val (u'.val * k.val)) ∧
      HarmonicAnalysis.SmoothWeakIntegral.HasIntegral τ.π.representation m.ν f ((j (A v)).val k.val)

/-- Laurent polynomial evaluation on a system of monomials. -/
def laurent {V : Type*} [AddCommGroup V] [Module ℂ V] (p : Λ →₀ V) (z : Λ → ℂ) : V :=
  p.sum fun x c => z x • c

/-- A single operator fraction for an entire fixed space. -/
structure IntertwinerFraction (Λ : AddSubgroup E) (H : Type r) (H' : Type t)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H'] where
  num : Λ →₀ (H →L[ℂ] H')
  den : Λ →₀ ℂ

namespace IntertwinerFraction

variable (A : IntertwinerFraction Λ H H')

def value (z : Λ → ℂ) : H →L[ℂ] H' := (laurent A.den z)⁻¹ • laurent A.num z

def imaginary (s : RealTorus Λ) : H →L[ℂ] H' := A.value (fun x => phase x s)

/-- A genuine open convergence region in the topology of pointwise convergence,
with agreement throughout the interior of the integral domain off the denominator. -/
def Continues (m : RadicalMeasure L Q)
    (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0) : Prop :=
  letI : TopologicalSpace (ComplexTwist Λ) := TopologicalSpace.induced twistValues inferInstance
  let D := interior {z | ∃ T, StandardIntegral L Q e τ m i j z T}
  (∃ z ∈ D, laurent A.den (twistValues z) ≠ 0) ∧
    ∀ z ∈ D, laurent A.den (twistValues z) ≠ 0 →
      StandardIntegral L Q e τ m i j z (A.value (twistValues z))

/-- A unitary parameter at which the fraction is defined and invertible. -/
def regular : Set (RealTorus Λ) :=
  {s | laurent A.den (fun x => phase x s) ≠ 0 ∧ (A.imaginary s).IsInvertible}

/-- Both Laurent polynomials are invariant under characters from the ambient group. -/
def Relative : Prop :=
  ∀ x ∈ A.num.support ∪ A.den.support, Weighted.leviHeightLinear L.L (e.symm x) = 0

end IntertwinerFraction

/-- The common-level standard integral continues rationally, is generically
invertible and admits a presentation in the relative height lattice. -/
def StandardIntertwiningStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L Q : SourceLevi X M) {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M),
    CommonLevi L Q → FullLattice Λ →
    Nonempty (RadicalMeasure L Q) ∧
    (∀ N : OpenSubgroup (rationalPoints X.G), ∃ N' ≤ N, FlatLevel L N' ∧ FlatLevel Q N') ∧
    ∀ (m : RadicalMeasure L Q) (N : OpenSubgroup (rationalPoints X.G))
      {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
      (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0),
      FlatLevel L N → FlatLevel Q N → FixedBlock L e τ N i → FixedBlock Q e τ N j →
      (∃ A : IntertwinerFraction Λ H H', A.Continues L Q e τ m i j ∧ A.Relative L e) ∧
      ∀ A : IntertwinerFraction Λ H H', A.Continues L Q e τ m i j →
        IsOpen A.regular ∧ Dense A.regular ∧
        (∀ B : IntertwinerFraction Λ H H', B.Continues L Q e τ m i j →
          ∀ z : ComplexTwist Λ,
            laurent B.den (twistValues z) • laurent A.num (twistValues z) =
            laurent A.den (twistValues z) • laurent B.num (twistValues z)) ∧
        (A.Relative L e → ∀ {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
          (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ),
          DualProjection (projectLinear L e g) pull → ∀ s t,
            (s + pull t ∈ A.regular ↔ s ∈ A.regular) ∧ A.imaginary (s + pull t) = A.imaginary s)

end Langlands.Stabilization.Local.WeightedPadic
