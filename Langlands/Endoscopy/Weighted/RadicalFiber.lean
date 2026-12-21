import Langlands.Endoscopy.Weighted.OrbitAssembly
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # From Levi quotient integrals to integrals in radical coordinates -/

noncomputable section
open Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}
  {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
  {B : TwistedSpace M X} {H : Subgroup M}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- A fixed test and character on a moving orbit, with an external scalar
and a weight on the conjugating group. -/
structure MovingOrbit (F : Type t) [Field F] (I : Type) (B : TwistedSpace M X)
    (H : Subgroup M) where
  p : Torus F I → X
  hp : ∀ b, H ≤ B.centralizer (p b)
  ω : M →* ℂˣ
  hω : ∀ h : H, ω h = 1
  f : X → ℂ
  v : Torus F I → M → ℂ
  hv : ∀ b, ∀ h : H, ∀ x, v b (h.val * x) = v b x
  δ : Torus F I → ℂ

namespace MovingOrbit
variable (P : MovingOrbit F I B H)

def integrand (b : Torus F I) : LeftQuotient H → ℂ :=
  twistedIntegrand B (P.p b) H (P.hp b) P.ω P.hω P.f (P.v b) (P.hv b)

def integral (ν : Measure (LeftQuotient H)) (b : Torus F I) : ℂ :=
  P.δ b * ∫ q, P.integrand b q ∂ν

/-- One piece of the quotient measure in product coordinates. The fixed
scalar may absorb factors locally constant near the identity. -/
def Piece (S : Finset (I → ℤ)) (σ : Measure (LeftQuotient H)) : Prop :=
  ∃ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (Φ : Finset E) (a : Submodule ℝ E) (A : C.LeviData Φ a)
    (V : OrbitChart.ExtremalData A) (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F)
    (j : rationalPoints R.G →* M) (r : C.X → M) (k : C.Y → M) (c : ℂ),
    C.L.K.Nonempty ∧ IsRootSet Φ ∧ IsLeviSpace Φ a ∧ V.Realizes w ∧ V.Denominators w ∧
    V.Bounds w ∧ A.Corrects (fun b x n => P.v b (r x * j n.val)) ∧
    MeasurePreserving (fun z : C.Y × C.X × RationalPoint.unipotent R.χ =>
      leftQuotientMap H (r z.2.1 * j z.2.2.val * k z.1)) (C.dy.prod (C.dx.prod C.du)) σ ∧
    ∀ᶠ b in 𝓝[positions F S] 1, P.δ b = c * R.factor b ∧
      ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
        let g := r x * j n.val * k y
        C.pull b y x n = P.f (B.conj g (P.p b)) * (P.ω g : ℂ) ∧
        (C.pull b y x n ≠ 0 → P.v b g = P.v b (r x * j n.val))

/-- Finitely many pieces suffice, with no disjointness required beyond the
measure identity. -/
def Cover (S : Finset (I → ℤ)) (ν : Measure (LeftQuotient H)) : Prop :=
  ∃ (n : ℕ) (σ : Fin n → Measure (LeftQuotient H)), ν = ∑ i, σ i ∧
    ∀ i, P.Piece.{t,m,e,u,v} S (σ i)

end MovingOrbit

/-- Fubini in each chart identifies the normalized Levi integral on the
generic locus with a finite sum of corrected radical integrals. -/
def RadicalFiberStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
    {B : TwistedSpace M X} {H : Subgroup M} (P : MovingOrbit F I B H)
    (ν : Measure (LeftQuotient H)), P.Cover.{t,m,e,u,v} S ν →
    (∀ᶠ b in 𝓝[positions F S] 1, Integrable (P.integrand b) ν) →
    ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S), GenericEq S (P.integral ν) g

end Langlands.Endoscopy.Weighted.Unramified
