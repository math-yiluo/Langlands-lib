import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Endoscopy.SimultaneousTransfer.EllipticContainment
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Character integration, parabolic induction and the elliptic local pairing -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

/-- Integrable representatives on compact tests, with covariance on regular orbits. -/
def Characters : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ τ : TemperedOmega.{u} M,
    ∃ Θ : rationalPoints M.G → ℂ,
      (∀ (p : Regular M.α) x,
        Θ ((rationalTwist M.α).conj x p.val) = (M.D.ω x : ℂ) * Θ p.val) ∧
      ∀ f : SchwartzBruhat (rationalPoints M.G),
        Integrable (fun y => Θ y * f y) M.D.dg ∧
        τ.trace f = ∫ y, Θ y * f y ∂M.D.dg

/-- The zero-integral consequence of twisted Weyl integration. No character weight. -/
def Weyl : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    (h : rationalPoints M.G → ℂ), Integrable h M.D.dg →
    (∀ p : Regular M.α, sqrtDiscriminant M.α p.val *
      orbital (rationalTwist M.α) p.val le_rfl (M.D.full p) 1 h = 0) →
    (∫ y, h y ∂M.D.dg) = 0

/-- Realize a nonelliptic regular point as an elliptic row of a rational Levi,
with compatible measures and restricted character. -/
def EllipticLevi : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ p : Regular X.α, ¬ EllipticAt X.α p.val →
    (rationalTwist X.α).centralizer p.val ≤ X.D.ω.ker →
    ∃ (M : SourceSpace F) (L : SourceLevi X M) (q : L.L.regular),
      L.L.ambient q = p ∧ EllipticAt M.α q.val.val ∧ AdmissibleCharacter M

/-- Normalized induction of a tempered trace, tested against the constant term. -/
def Induction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    AdmissibleCharacter X → AdmissibleCharacter M → ∀ τ : TemperedOmega.{u} M,
    ∃ σ : TemperedOmega.{u} X, ∀ (f : SchwartzBruhat (rationalPoints X.G))
      (g : SchwartzBruhat (rationalPoints M.G)),
      (∀ y, g y = L.L.chart.constant X.D.ω f y) → σ.trace f = τ.trace g

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- The strongly regular elliptic locus in left coordinates. -/
def locus : Set (rationalPoints M.G) :=
  {y | Nonempty (RegularModel M.α y) ∧ EllipticAt M.α y}

/-- The local trace pairing with a compact open elliptic test in the second slot.
The positive factors allow arbitrary pointwise choices of full stabilizer measures. -/
def EllipticPairing : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M →
    ∃ (c : Regular M.α → ℝ) (J : SchwartzBruhat (rationalPoints M.G) → rationalPoints M.G → ℂ),
      (∀ p : Regular M.α, EllipticAt M.α p.val → 0 < c p ∧
        ∀ f, ∀ᶠ y in 𝓝 p.val, y ∈ locus M ∧ J f y = c p * M.D.fullIntegral p f) ∧
      ∀ V : Set (rationalPoints M.G), IsCompact V → IsOpen V → V ⊆ locus M →
        ∃ (I : Type) (_ : MeasurableSpace I) (dm : Measure I) (a : I → ℂ)
          (π : I → TemperedOmega.{u} M),
          ∀ f, Integrable (fun i => a i * (π i).trace f) dm ∧
            (∫ y in V, J f y ∂M.D.dg) = ∫ i, a i * (π i).trace f ∂dm

/-- The two kernel implications and descent of the continuous family from local inputs. -/
def Reduction : Prop :=
  Characters.{u} → Weyl → EllipticLevi → Induction.{u} → EllipticPairing.{u} →
    TemperedTraceStatement.{u,v}

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
