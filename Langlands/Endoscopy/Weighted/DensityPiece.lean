import Langlands.Endoscopy.Weighted.DensityChart
import Langlands.Endoscopy.Weighted.RadicalFiber

/-! # Moving orbits with a unipotent density -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
  {B : TwistedSpace M X} {H : Subgroup M}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- On the support in the original radical variable the unipotent
coordinate can be read off from the additive Haar coordinates. -/
def DensityActiveStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {A : DensityData.{t,m} R} (Q : A.Coordinates) (D : ℕ),
    ∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ p ∂Q.π, ∀ᵐ n ∂A.du,
      (Q.chart D).pull b y p n ≠ 0 → p.1 ∈ A.T ∧ p.1 = p.2.1

namespace DensityData
variable (A : DensityData.{t,m} R) (P : MovingOrbit F I B H)

/-- Quotient disintegration and conjugacy in the original variables, before
introducing any auxiliary coordinate. -/
structure Presentation (σ : Measure (LeftQuotient H)) where
  j : rationalPoints R.G →* M
  i : rationalPoints R.G → X
  r : A.X → M
  k : A.Y → M
  c : ℂ
  measure : MeasurePreserving (fun z : A.Y × A.X × RationalPoint.unipotent R.χ =>
    leftQuotientMap H (r z.2.1 * j z.2.2.val * k z.1)) (A.dy.prod (A.ν.prod A.du)) σ
  intertwine : ∀ (n : RationalPoint.unipotent R.χ) (g : rationalPoints R.G),
    i (n.val⁻¹ * g * n.val) = B.conj (j n.val) (i g)
  trivial : ∀ n : RationalPoint.unipotent R.χ, P.ω (j n.val) = 1
  conjugate : ∀ᶠ b in 𝓝[positions F S] 1, P.δ b = c * R.factor b ∧ ∀ᵐ x ∂A.ν,
    B.conj (r x) (P.p b) = i (R.a b * A.ξ x : RationalPoint.levi R.χ) ∧
    ∀ y g, A.test b y x g = P.f (B.conj (k y) (i g)) * (P.ω (r x * k y) : ℂ)

variable {A P} {σ : Measure (LeftQuotient H)} {D : ℕ} {Q : A.Coordinates}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E} {L : (Q.chart D).LeviData Φ a}

/-- Height and extremal vector formulas on the radical. The vector is
expressed using the original unipotent variable, uniformly in the extra variable. -/
def Presentation.Heights (U : A.Presentation P σ) (V : OrbitChart.ExtremalData L)
    (w : V.Λ → Torus F I → (A.idx → F) → V.κ → F) : Prop :=
  ∃ h : RationalPoint.unipotent R.χ → Finset E → a,
    (∀ n, IsPositiveOrthogonalSet Φ a (-(h n))) ∧
    (∀ n b p l, IsPositiveOrthogonalSet Φ l.val (-(L.G l b p n)) ∧
      HeightsUnder Φ Φ l.val a (L.G l b p n) (h n)) ∧
    (∀ n : RationalPoint.unipotent R.χ, ∀ C ∈ parabolics Φ a, ∀ j, let ω := V.index C j
      ‖V.rep ω n.val⁻¹ (V.v ω)‖ ^ V.s = Real.exp (-V.weight ω (h n C))) ∧
    ∀ᶠ b in 𝓝[positions F S] 1,
      (∀ᵐ x ∂A.ν, ∀ᵐ n ∂A.du,
        (x ∈ A.T → ∀ z : A.Z, ∀ ω, w ω b (A.e ((x,z),radicalChange R.χ (R.a b * A.ξ x) n)) =
          V.rep ω n.val⁻¹ (V.v ω)) ∧
        P.v b (U.r x * U.j n.val) = P.v b (U.j n.val) ∧
        ∀ y, P.v b (U.r x * U.j n.val * U.k y) = P.v b (U.r x * U.j n.val)) ∧
      ∀ n : RationalPoint.unipotent R.χ, P.v b (U.j n.val) =
        twistedWeight Φ a (modified a (h n) L.α (parameters L.χ L.c b))

end DensityData

/-- The same scalar, character and quotient measure give a piece for the
moving orbit when the rational vectors have the stated poles and bounds. -/
def DensityPresentationStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
    {B : TwistedSpace M X} {H : Subgroup M} {P : MovingOrbit F I B H}
    {σ : Measure (LeftQuotient H)} {A : DensityData.{t,m} R} (U : A.Presentation P σ)
    {D : ℕ} {Q : A.Coordinates} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E}, IsRootSet Φ → IsLeviSpace Φ a →
    ∀ {L : (Q.chart D).LeviData Φ a} (V : OrbitChart.ExtremalData L)
      (w : V.Λ → Torus F I → (A.idx → F) → V.κ → F),
      U.Heights V w → V.Denominators w → V.Bounds w → P.Piece.{t,m,e,u,v} S σ

def DensityPieceStatement : Prop :=
  DensityActiveStatement.{t,m} ∧ DensityPresentationStatement.{t,m,e,u,v}

end Langlands.Endoscopy.Weighted.Unramified
