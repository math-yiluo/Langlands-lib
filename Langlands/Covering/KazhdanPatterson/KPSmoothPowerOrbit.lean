import Langlands.Covering.KazhdanPatterson.KPSmoothAntiGenuineDensity
import Langlands.Covering.KazhdanPatterson.KPOrbitalTestMultipliers
import Langlands.Covering.KazhdanPatterson.KPLeviUnipotentComparison
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.GroupScheme.GeneralLinearRelativeDimension

/-! Smooth testing of the unipotent coefficient differences. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology Global TraceFormula QuotientIntegration BaseChange KTheory
open Covering.CentralCover KPLeviClass
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
open scoped CompactlySupported Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} {ι : Type*}

/-- Index the central remainder by distinct rational power classes. -/
def KPLeviClass.centralPowerIndex (B : BlockShape r) (n : ℕ) (S : Set (KTheory.NumberFieldPlace K)) :=
  {t : KPLeviClass B K // ∃ y, CentralResidual B S y ∧ KPLeviClass.mk B (y ^ n) = t}

namespace KPLeviClass.centralPowerIndex
variable {B : BlockShape r} {S : Set (KTheory.NumberFieldPlace K)}

/-- Choose a supported linear preimage for each power. -/
def rep (i : centralPowerIndex B n S) : B.Levi K := i.property.choose

theorem residual (i : centralPowerIndex B n S) : CentralResidual B S i.rep :=
  i.property.choose_spec.1

theorem power (i : centralPowerIndex B n S) : KPLeviClass.mk B (i.rep ^ n) = i.val :=
  i.property.choose_spec.2

theorem injective : Function.Injective (fun i : centralPowerIndex B n S =>
    KPLeviClass.mk B (i.rep ^ n)) := by
  intro i j hij
  exact Subtype.ext (i.power.symm.trans (hij.trans j.power))

end KPLeviClass.centralPowerIndex

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
  (B : BlockShape r)
local notation "E" => C.datum.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "Y" => fun x : B.Levi K => C.rationalLift (B.leviEmbedding K (x ^ n))

/-- Extend the smooth orbital identity to continuous compact tests. -/
theorem powerOrbitVanishing_of_smooth (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (x : ι → B.Levi K)
    (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) (d : ι → ℂ) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) (x i))))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) (x i)) id))) →
      (∀ f : E → ℂ, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f →
        ∑' i, d i * orbitalIntegral ((Y) (x i)) (ν i) f = 0) → C.PowerOrbitVanishing B x d := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro ν hn hf hm
  have hp : IsQuotientMap P :=
    (kpNumberFieldAdelicProjection_isOpenMap C.datum C.levels C.proj).isQuotientMap
      (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
      (kpNumberFieldAdelicProjection_surjective C.datum)
  have hk (z w : E) (he : P z = P w) : ∃ a, z = κ a * w := by
    have he' := (kpNumberFieldAdelicProjection_eq_one_iff C.datum (z * w⁻¹)).mp
      (by rw [map_mul, map_inv, he, mul_inv_cancel])
    exact ⟨_, mul_inv_eq_iff_eq_mul.mp he'⟩
  have cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hs := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  have D := C.powerOrbitFamily B hr h1 hB x hx
  refine ⟨ν, hn, hf, fun f ha => (D.mem_orbitalKernel hf d f).mp ?_⟩
  refine ha.mem_of_smooth cov hs hp D.injective hk D.kernel _ (D.orbitalKernel hf d).property ?_
  exact fun g hg hsm => (D.mem_orbitalKernel hf d g).mpr (hm g hg hsm)

variable (S : Set (KTheory.NumberFieldPlace K)) (a b : KPLeviClass B K → ℂ)
local notation "I" => centralPowerIndex B n S
local notation "Z" => fun i : I => (Y) (centralPowerIndex.rep i)

/-- The central remainder may be tested on smooth anti-genuine functions using
one linear representative per supported residual power class. -/
theorem centralVanishing_of_smooth (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hv : B.length = 1 →
      letI := C.topology
      letI := C.datum.adelicTopology
      letI : MeasurableSpace E := borel E
      ∃ ν : ∀ i : I, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Z) i))),
        (∀ i, ν i ≠ 0) ∧
        (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
          (twistedOrbitFunction (MonoidHom.id E) ((Z) i) id))) ∧
        ∀ f : E → ℂ, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f →
          ∑' i : I, (b i.val - a (KPLeviClass.mk B i.rep)) * orbitalIntegral ((Z) i) (ν i) f = 0) :
    C.CentralVanishing B S a b := by
  intro hB
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace E := borel E
  obtain ⟨ν, hn, hf, hm⟩ := hv hB
  refine ⟨I, centralPowerIndex.rep, fun i => i.residual.1.primary B S,
    centralPowerIndex.injective, fun y hy => ?_, C.powerOrbitVanishing_of_smooth B hr h1 hB
      _ centralPowerIndex.injective _ ν hn hf ?_⟩
  · let i : I := ⟨_, y, hy, rfl⟩
    exact ⟨i, i.power⟩
  · intro f ha hs
    simpa only [centralPowerIndex.power] using hm f ha hs

end KPTraceCoverData
end Langlands.KazhdanPatterson
