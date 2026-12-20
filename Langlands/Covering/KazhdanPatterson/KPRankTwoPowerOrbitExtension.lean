import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitExtension
import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverClassPeriod
import Langlands.Covering.KazhdanPatterson.KPSplitFactorRelativeUnit
import Langlands.TraceFormula.AdelicRegularConjugacy

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero r
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
private local instance : T2Space (N) := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
local notation "τ" => (q).comp σ
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
local notation "Z" => twistedCentralizer (MonoidHom.id _)

local notation "O" => twistedOrbitFunction (MonoidHom.id _)
local notation "V" => kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  (x : RationalGL K (r+1)) (hx : IsRegularSemisimple (x ^ n))
  (u : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))

omit [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))] in
private theorem root_closed (h : IsRegularSemisimple x) :
    IsClosed (Set.range fun y : N => y⁻¹ * R x * y) :=
  isClosed_normOneRationalConjugacyOrbit K (r+1) hr x h (R x) rfl

theorem regularPowerOrbit_compact :
    Continuous (V x hx (kpTrace_good_power C hx) u) ∧
      HasCompactSupport (V x hx (kpTrace_good_power C hx) u) := by
  have hZ : Z (R x) = Z (R (x ^ n)) := Subgroup.ext (mem_powerCentralizer_iff x hx)
  refine projectedOrbit_compact hop (τ (x ^ n)) (R (x ^ n)) (coverRational_projection C _)
    (root_closed (x ^ n) hx) _ hZ u (fun g => ?_)
  exact (kpTraceProjectedOrbit_mk D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx) u g).trans
    (by rw [map_one, one_mul]; rfl)

/-- A compactly supported ordinary test for the contribution of the class of `x ^ n`.
Only the restriction to the orbit of `x` is prescribed. -/
def powerOrbitExtension : C_c(↥N, ℂ) :=
  closedOrbitExtension (R x) (root_closed x (kp_regular_of_power hx))
    (V x hx (kpTrace_good_power C hx) u) (regularPowerOrbit_compact C x hx u).1
      (regularPowerOrbit_compact C x hx u).2

theorem powerOrbitExtension_spec :
    O (R x) (powerOrbitExtension C x hx u) = V x hx (kpTrace_good_power C hx) u :=
  closedOrbitExtension_spec _ _ _ _ _

theorem powerOrbitExtension_mk (g : M) :
    powerOrbitExtension C x hx u ((p g)⁻¹ * R x * p g) = u (g⁻¹ * τ (x ^ n) * g) := by
  refine (congrFun (powerOrbitExtension_spec C x hx u) (leftQuotientMap (Z (R x)) (p g))).trans ?_
  exact (kpTraceProjectedOrbit_mk D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx) u g).trans
    (by rw [map_one, one_mul]; rfl)

/-- The contribution is the ordinary rational class integral at the root, with the
same window and measure and the test extended from that root's orbit. -/
theorem coveringClassPeriod_eq_ordinary (B : Set Y) :
    coveringClassPeriod C u B (ConjClasses.mk (x ^ n)) =
      ∫ y in B, rationalClassKernel Δ R (powerOrbitExtension C x hx u) (ConjClasses.mk x) y
        ∂ordinaryPeriodMeasure K r := by
  rw [coveringClassPeriod_power C u B x hx, ← powerOrbitExtension_spec C x hx u,
    ← rationalClassKernel_eq_series kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
      (Z (R x)) x (fun _ => Iff.rfl) (powerOrbitExtension C x hx u) (f := O (R x) (powerOrbitExtension C x hx u)) (fun _ => rfl)]

end Langlands.KazhdanPatterson.RankTwoMoments
