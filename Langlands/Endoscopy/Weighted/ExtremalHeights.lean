import Langlands.Endoscopy.Weighted.OrbitIntegrability
import Langlands.Endoscopy.Weighted.TorusCancellation

/-! # Extremal vectors and the logarithmic coordinates of modified heights -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation LocalField

universe t m e

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- Near one, the symmetric logarithm of a power retains the constant
from the integer multiplier, even in residue characteristic dividing it. -/
def SymmetricPowerStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ᶠ x in 𝓝[≠] (1 : F), x - x⁻¹ ≠ 0 ∧ x ^ n - (x ^ n)⁻¹ ≠ 0 ∧
      Real.log (residueNormalizedAbsoluteValue F (x ^ n - (x ^ n)⁻¹)) =
        Real.log (residueNormalizedAbsoluteValue F (n : F)) +
        Real.log (residueNormalizedAbsoluteValue F (x - x⁻¹))

namespace OrbitChart

variable {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E}

/-- A fresh family of polynomial vectors in the original integration variables. -/
structure PolynomialList where
  Ω : Type
  κ : Type
  [fo : Fintype Ω]
  [fk : Fintype κ]
  p : Ω → κ → MvPolynomial ((I ⊕ I) ⊕ C.L.ι) F
  degree : ∀ (z : I ⊕ I → F) ω k,
    (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) (p ω k)).totalDegree ≤ D
  witness : ∀ ω, ∃ x ∈ C.L.K, ∃ k,
    MvPolynomial.eval (Sum.elim (splitParameters (1 : Torus F I)) x) (p ω k) ≠ 0

attribute [instance] PolynomialList.fo PolynomialList.fk

/-- The change of list preserves the test, all measure data and the chart map. -/
def relist (B : C.PolynomialList) : OrbitChart.{t,m} R D where
  X := C.X
  dx := C.dx
  ξ := C.ξ
  du := C.du
  Y := C.Y
  dy := C.dy
  test := C.test
  L := { J := I ⊕ I, ι := C.L.ι, Ω := B.Ω, κ := B.κ, μ := C.L.μ, K := C.L.K,
         compact := C.L.compact, φ := C.L.φ, measurable := C.L.measurable,
         bounded := C.L.bounded, absolute := fun _ => false, P := B.p, degree := B.degree }
  j := id
  θ := C.θ
  u := C.u
  compatible := C.compatible
  coordinates := C.coordinates
  nonvanishing := B.witness
  locallyConstant := C.locallyConstant
  support := C.support

variable {C} (A : C.LeviData Φ a)

def LeviData.relist (B : C.PolynomialList) : (C.relist B).LeviData Φ a where
  Ω := A.Ω
  α := A.α
  roots := A.roots
  χ := A.χ
  c := A.c
  allowed := A.allowed
  G := A.G

open scoped CategoryTheory.MonObj

/-- Weight coordinates on each chamber, with roots oriented opposite to the
reference chamber. Multiple characters can have a common reduced direction. -/
structure ExtremalData where
  Λ : Type
  κ : Type
  J : Type
  B : Type
  [fl : Fintype Λ]
  [fk : Fintype κ]
  [fj : Fintype J]
  [fb : Fintype B]
  [nk : Nonempty κ]
  s : ℝ
  positive : 0 < s
  normalization : ∀ x : F, residueNormalizedAbsoluteValue F x = ‖x‖ ^ s
  weight : Λ → a →ₗ[ℝ] ℝ
  index : Finset E → J → Λ
  dual : Finset E → J → a
  recover : ∀ P ∈ parabolics Φ a, ∀ x : a, x = ∑ j, weight (index P j) x • dual P j
  rep : Λ → rationalPoints R.G →* Module.End F (κ → F)
  v : Λ → κ → F
  unit : ∀ ω, ‖v ω‖ = 1
  ψ : B → I → ℤ
  q : A.Ω → B
  mult : A.Ω → ℕ
  pos : ∀ i, 0 < mult i
  power : ∀ i, ∀ b : Torus F I, eval (A.χ i) b = eval (ψ (q i)) b ^ mult i
  avoid : ∀ b ∈ positions F S, ∀ r, eval (ψ r) b ≠ 1
  order : Λ → B → ℕ
  pairing : ∀ P ∈ parabolics Φ a, ∀ j r, (order (index P j) r : ℝ) =
    weight (index P j) (∑ i with q i = r ∧ A.α i ∈ P, A.c i • restrictedRoot a (A.α i))

attribute [instance] ExtremalData.fl ExtremalData.fk ExtremalData.fj ExtremalData.fb ExtremalData.nk

namespace ExtremalData
variable {A} (V : ExtremalData A)

def factor (ω : V.Λ) (b : Torus F I) : F :=
  ∏ r, ((eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹) ^ V.order ω r

/-- The raw vector is expressed in the coordinates after the radical change.
The representation and height identities are needed only on the test support. -/
def Realizes (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F) : Prop :=
  ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
    C.pull b y x n ≠ 0 →
    (∀ ω, w ω b (C.θ (x, radicalChange R.χ (R.a b * C.ξ x) n)) =
      V.rep ω (n : rationalPoints R.G)⁻¹ (V.v ω)) ∧
    ∃ H : Finset E → a, IsPositiveOrthogonalSet Φ a (-H) ∧
      (∀ L, IsPositiveOrthogonalSet Φ L.val (-(A.G L b x n)) ∧
        HeightsUnder Φ Φ L.val a (A.G L b x n) H) ∧
      ∀ P ∈ parabolics Φ a, ∀ j, let ω := V.index P j
        ‖V.rep ω (n : rationalPoints R.G)⁻¹ (V.v ω)‖ ^ V.s = Real.exp (-V.weight ω (H P))

/-- A rational expression before the correction, with a possible unit at one
and a list of primitive wall factors allowing repetitions. -/
def Denominators (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F) : Prop :=
  ∀ ω, ∃ (N : ℕ) (α : Fin N → I → ℤ) (u : Torus F I → F),
    (∀ j, Primitive (α j)) ∧ (∀ b ∈ positions F S, walls α b ≠ 0) ∧
    ContinuousAt u 1 ∧ u 1 ≠ 0 ∧
    ∃ f : V.κ → Torus F I → (C.L.ι → F) → F, (∀ k, f k ∈ space F I C.L.ι D) ∧
      ∀ᶠ b in 𝓝[positions F S] 1, ∀ z k, f k b z = u b * walls α b * w ω b z k

/-- Bounds for the corrected vector. No uniformity in `z` is assumed. -/
def Bounds (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F) : Prop :=
  ∀ ω, ∃ U : Set (C.L.ι → F), IsOpen U ∧
    (∀ z ∈ U, ∃ M : ℝ, ∀ᶠ b in 𝓝[positions F S] 1, ‖V.factor ω b • w ω b z‖ ≤ M) ∧
    ∃ z ∈ U ∩ C.L.K, ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝[positions F S] 1,
      c ≤ ‖V.factor ω b • w ω b z‖

end ExtremalData
end OrbitChart

/-- After replacing the polynomial list, the same heights satisfy the
coordinate condition with coefficients independent of the central point. -/
def ExtremalCoordinatesStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), Dense (positions F S) →
    ∀ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D), C.L.K.Nonempty →
    ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E) (A : C.LeviData Φ a) (V : OrbitChart.ExtremalData A)
    (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F),
    V.Realizes w → V.Denominators w → V.Bounds w →
      ∃ B : C.PolynomialList, (A.relist B).HasCoordinates

/-- The limit in the defining weighted orbital expression, with the original
measures, test and intermediate heights. -/
def ExtremalLimitStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D), C.L.K.Nonempty →
    ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a) (V : OrbitChart.ExtremalData A)
    (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F),
    V.Realizes w → V.Denominators w → V.Bounds w →
      (∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b) ∧
      let z := limUnder (𝓝[positions F S] 1) A.deformation
      CompactValue.{t,m} S A.deformation z ∧ Tendsto A.deformation (𝓝[positions F S] 1) (𝓝 z)

def ExtremalHeightsStatement : Prop :=
  SymmetricPowerStatement.{t} ∧ ExtremalCoordinatesStatement.{t,m,e} ∧
  ExtremalLimitStatement.{t,m,e}

end Langlands.Endoscopy.Weighted.Unramified
