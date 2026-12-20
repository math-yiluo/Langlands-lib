import Langlands.Endoscopy.Weighted.LeviWeight
import Langlands.Endoscopy.Weighted.RadicalTerms

/-! # The signed Levi deformation in polynomial orbit coordinates -/

noncomputable section
open Classical Filter Topology CategoryTheory AlgebraicGeometry MeasureTheory Module
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight BasisRestriction

universe t m e

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- Data common to every weight in the same orbital integral. Polynomial
vectors are recorded once, before choosing factors or their multiplicities. -/
structure OrbitChart (R : RadicalOrbit F S) (D : ℕ) where
  X : Type t
  [mX : MeasurableSpace X]
  dx : Measure X
  [sx : SigmaFinite dx]
  ξ : X → RationalPoint.levi R.χ
  du : Measure (RationalPoint.unipotent R.χ)
  [hu : du.IsHaarMeasure]
  [su : SigmaFinite du]
  Y : Type m
  [tY : TopologicalSpace Y]
  [cY : CompactSpace Y]
  [mY : MeasurableSpace Y]
  [oY : OpensMeasurableSpace Y]
  dy : Measure Y
  [fy : IsFiniteMeasure dy]
  test : Torus F I → Y → X → rationalPoints R.G → ℂ
  L : LogChart F D
  j : L.J → I ⊕ I
  θ : X × RationalPoint.unipotent R.χ → L.ι → F
  u : Torus F I → Y → (L.ι → F) → ℂ
  compatible : ∀ᵐ x ∂dx, R.Compatible (ξ x)
  coordinates : MeasurePreserving θ (dx.prod du) L.μ
  nonvanishing : L.Nonvanishing (splitParameters 1 ∘ j)
  locallyConstant : ∀ y, ∀ z ∈ L.K, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), u w.1 w.2.1 w.2.2 = u 1 y z
  support : ∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ x ∂dx, ∀ᵐ n : RationalPoint.unipotent R.χ ∂du,
    test b y x ((R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) =
      L.K.indicator (fun z => L.φ z * u b y z) (θ (x, n))

attribute [instance] OrbitChart.mX OrbitChart.sx OrbitChart.hu OrbitChart.su
  OrbitChart.tY OrbitChart.cY OrbitChart.mY OrbitChart.oY OrbitChart.fy

namespace OrbitChart
variable {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)

abbrev Weight := Torus F I → C.X → RationalPoint.unipotent R.χ → ℂ

def orbital (w : C.Weight) : Torus F I → ℂ := R.term C.dx C.ξ C.du C.dy C.test w

def pull (b : Torus F I) (y : C.Y) (x : C.X) (n : RationalPoint.unipotent R.χ) : ℂ :=
  C.test b y x ((n : rationalPoints R.G)⁻¹ * (R.a b * C.ξ x : RationalPoint.levi R.χ) *
    (n : rationalPoints R.G))

/-- Integrability at each stage, in the order used by `RadicalOrbit.term`. -/
def IntegrableAt (w : C.Weight) (b : Torus F I) : Prop :=
  let f := fun y x n => C.pull b y x n * w b x n
  (∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, Integrable (f y x) C.du) ∧
  (∀ᵐ y ∂C.dy, Integrable (fun x => ∫ n, f y x n ∂C.du) C.dx) ∧
  Integrable (fun y => ∫ x, ∫ n, f y x n ∂C.du ∂C.dx) C.dy

/-- Norms of the polynomial vectors, evaluated in the new radical variable. -/
def values (b : Torus F I) (x : C.X) (n : RationalPoint.unipotent R.χ) (ω : C.L.Ω) : ℝ :=
  C.L.norms (splitParameters b ∘ C.j) ω (C.θ (x, radicalChange R.χ (R.a b * C.ξ x) n))

def product {k : ℕ} (p : Fin k → C.L.Ω) : C.Weight :=
  fun b x n => (logWeight (fun _ => false) (C.values b x n ∘ p) : ℂ)

end OrbitChart

/-- Repetitions of the same logarithm in a product are allowed. -/
def OrbitProductsStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (k : ℕ) (p : Fin k → C.L.Ω),
    C.orbital (C.product p) ∈ radicalTerms.{t,m} F I S D ∧
    ∀ᶠ b in 𝓝[positions F S] 1, C.IntegrableAt (C.product p) b

namespace OrbitChart
variable {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A single term in a parabolic decomposition, with the family of
intermediate heights on the same domain and with the same test. -/
structure LeviData (Φ : Finset E) (a : Submodule ℝ E) where
  Ω : Type
  [finite : Fintype Ω]
  α : Ω → E
  roots : ∀ i, α i ∈ Φ
  χ : Ω → I → ℤ
  c : Ω → ℝ
  allowed : ∀ L : leviSpaces Φ a, ∀ s : Index (normal a L.val) (finrank ℝ (normal a L.val))
    (directions a α), Permitted S (χ ∘ enumerate s)
  G : ∀ L : leviSpaces Φ a, Torus F I → C.X → RationalPoint.unipotent R.χ → Finset E → L.val

attribute [instance] LeviData.finite

variable {Φ : Finset E} {a : Submodule ℝ E} {C} (A : C.LeviData Φ a)

def LeviData.coefficient (L : leviSpaces Φ a) : BasisSum S :=
  basisSum (normal a L.val) (directions a A.α) (fun i => A.c i • directions a A.α i)
    A.χ S (A.allowed L)

def LeviData.weight (L : leviSpaces Φ a) : C.Weight :=
  fun b x n => twistedWeight Φ L.val (A.G L b x n)

def LeviData.deformation (b : Torus F I) : ℂ :=
  ∑ L : leviSpaces Φ a, (A.coefficient L).value b * C.orbital (A.weight L) b

/-- The vector coefficients are independent of the central parameter and
integration variables. Only the common translation can vary arbitrarily. -/
def LeviData.HasCoordinates : Prop :=
  ∃ Y : Finset E → C.L.Ω → a, ∀ᶠ b in 𝓝[positions F S] 1,
    ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du, C.pull b y x n ≠ 0 →
      ∃ (H : Finset E → a) (z : a), IsPositiveOrthogonalSet Φ a (-H) ∧
        (∀ L, IsPositiveOrthogonalSet Φ L.val (-(A.G L b x n)) ∧
          HeightsUnder Φ Φ L.val a (A.G L b x n) H) ∧
        ∀ P ∈ parabolics Φ a, modified a H A.α (parameters A.χ A.c b) P =
          z + ∑ ω, Real.log (C.values b x n ω) • Y P ω

end OrbitChart

/-- Reduction before the limit. Integrability is required for the original
orbital integrals. For the logarithmic products it follows from the chart. -/
def OrbitReductionStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a), A.HasCoordinates →
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b) →
      ∃ g ∈ Submodule.span ℂ (radicalTerms.{t,m} F I S D), GenericEq S A.deformation g

def OrbitDeformationStatement : Prop :=
  OrbitProductsStatement.{t,m} ∧ OrbitReductionStatement.{t,m,e}

end Langlands.Endoscopy.Weighted.Unramified
