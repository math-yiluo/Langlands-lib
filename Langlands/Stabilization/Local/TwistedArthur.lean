import Langlands.Stabilization.Local.TwistedRows
import Langlands.Endoscopy.Weighted.LocalVertices
import Langlands.Endoscopy.Weighted.IntegralNormalization

/-! # Arthur's integral at common regular points of a twisted Levi -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open _root_.CategoryTheory GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open MeasureTheory QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj ValuativeRel NNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v z w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M}

/-- Iwasawa data for all rational parabolics with the indicated Levi,
together with a projection of the valuation heights and a volume form. -/
structure ArthurData (L : SourceLevi X M) where
  model : IntegralModel ↥𝒪[F] F X.G
  chambers : Endoscopy.Weighted.LocalParabolics model (L.L.levi ≫ L.L.incl)
  V : Type v
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [ms : MeasurableSpace V]
  [borel : BorelSpace V]
  project : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] V
  volume : Measure V
  [haar : volume.IsAddHaarMeasure]

attribute [instance] ArthurData.norm ArthurData.space ArthurData.dim ArthurData.ms
  ArthurData.borel ArthurData.haar

namespace ArthurData
variable (D : ArthurData.{v} L)

/-- Parabolics preserved by the chosen point of the twisted Levi. -/
def fixed : Set (Fin (D.chambers.n + 1)) :=
  {a | SubgroupFunctor.range ((D.chambers.chart a).p ≫ (adjointAt X.α L.L.z).hom) =
    SubgroupFunctor.range (D.chambers.chart a).p}

def vertex (g : rationalPoints X.G) (a : D.fixed) : D.V :=
  D.chambers.vertex D.project g a.val

abbrev stabilizer (p : L.L.regular) :=
  neutralPoints (X.D.model (L.L.ambient p)).i

/-- Subtract a common base vertex before taking the quotient.
The base parabolic need not be fixed by the twist. -/
def vertices (p : L.L.regular) (q : LeftQuotient (stabilizer p)) (a : D.fixed) : D.V :=
  D.vertex q.out a - D.chambers.vertex D.project q.out 0

def integrand (p : L.L.regular) (f : SchwartzBruhat (rationalPoints X.G)) :=
  Endoscopy.Weighted.arthurIntegrand D.volume (D.vertices p)
    (weightedOrbit (rationalTwist X.α) (L.L.ambient p).val (X.D.le _) X.D.ω f)

def integral (p : L.L.regular) (f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  sqrtDiscriminant X.α (L.L.ambient p).val *
    Endoscopy.Weighted.arthurIntegral (X.D.neutral (L.L.ambient p)).ν D.volume (D.vertices p)
      (weightedOrbit (rationalTwist X.α) (L.L.ambient p).val (X.D.le _) X.D.ω f)

/-- Match the fixed chambers and the projected logarithmic heights before
taking convex hulls. Multiple occurrences of the same chamber are allowed. -/
structure HeightMatch (H : Geometry L) (e : D.V ≃ₗ[ℝ] H.V) (c : ℝ≥0) : Prop where
  compact : L.L.chart.K = D.model.integralPoints
  chambers : Set.range (fun i => SubgroupFunctor.range (H.D.parabolic i).incl) =
    Set.range (fun a : D.fixed => SubgroupFunctor.range (D.chambers.chart a.val).p)
  heights : ∀ g, Set.range (fun i => -H.D.height i g) =
    Set.range (fun a : D.fixed =>
      Real.log (LocalField.residueCardinality F : ℝ) • e (D.vertex g a))
  positive : 0 < c
  measure : H.dV = c • D.volume.map e

end ArthurData

def TwistedArthurStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (D : ArthurData.{v} L),
    (∀ (p : L.L.regular) (g : rationalPoints X.G),
      Endoscopy.Weighted.arthurWeight D.volume (D.vertices p (Quotient.mk _ g)) =
        Endoscopy.Weighted.arthurWeight D.volume (D.vertex g)) ∧
    (∀ p f, Integrable (D.integrand p f) (X.D.neutral (L.L.ambient p)).ν) ∧
    (∃ J : L.L.regular → SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ,
      ∀ p f, J p f = D.integral p f) ∧
    (∀ (H : Geometry L) (h : H.Equi) (e : D.V ≃ₗ[ℝ] H.V) (c : ℝ≥0),
      D.HeightMatch H e c → ∀ p f, H.raw h p f =
        (((c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^
          Module.finrank ℝ D.V : ℝ) : ℂ) * D.integral p f) ∧
    ∀ {T : Type z} [TopologicalSpace T] {U : Type w} [TopologicalSpace U]
      (P : OrbitParameter M.α T) (Q : OrbitParameter X.α U) (r : T → U),
      (∀ K, IsCompact K → IsCompact (r ⁻¹' K)) →
      (∀ p : L.L.regular, Q.value (L.L.ambient p).val = r (P.value p.val.val)) →
      ∀ f, ∃ K : Set T, IsCompact K ∧
        ∀ p : L.L.regular, P.value p.val.val ∉ K → D.integral p f = 0 ∧
          ∀ (H : Geometry L) (h : H.Equi) (e : D.V ≃ₗ[ℝ] H.V) (c : ℝ≥0),
            D.HeightMatch H e c → H.raw h p f = 0

end Langlands.Stabilization.Local.Twisted
