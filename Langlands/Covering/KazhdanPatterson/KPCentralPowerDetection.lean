import Langlands.Covering.KazhdanPatterson.KPOutsideUnitFactor
import Langlands.Covering.KazhdanPatterson.KPCoefficientCentralizerDimension

/-! Simultaneous detection of the unipotent terms in the sum over central translates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open _root_.MeasureTheory Filter
open scoped Classical
namespace Langlands.KazhdanPatterson
open BaseChange Global TraceFormula QuotientIntegration Covering.CentralCover KPLeviClass
open GeneralLinear (BlockShape)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n] {B : BlockShape r}
local notation "V" => KTheory.NumberFieldPlace K
local notation "U" => unipotentIndex B K
local notation "P" => centralPowerIndex B n (Set.univ : Set V)

namespace KPLeviClass.unipotentIndex

theorem residual (i : U) (S : Set V) : CentralResidual B S i.rep := by
  have he := i.semisimple
  refine ⟨?_, fun h => i.property.choose_spec.2.1
    (((unipotentOrbit_eq_one_iff B i.rep).mp h).symm.trans he), 1, he.trans (map_one _).symm⟩
  unfold CoefficientSupport
  rw [he]
  constructor
  · intro j
    apply KPPrimary.of_dvd_pow (Polynomial.irreducible_X_sub_C (1 : K)) (k := B.size j)
    simp only [Pi.one_apply, Units.val_one, Matrix.charpoly_one, Fintype.card_fin, map_one, dvd_refl]
  · intro v _ j
    simp only [Pi.one_apply, map_one]
    exact ⟨1, Subgroup.one_mem _, IsConj.refl _⟩

/-- Include the nonidentity unipotent classes in the power classes of the full
central remainder, without imposing integrality outside a particular set. -/
def central (n : ℕ) [NeZero n] (i : U) : centralPowerIndex B n (Set.univ : Set V) :=
  ⟨i.val, i.rep, i.residual Set.univ, i.power⟩

/-- The choice of preimage made in the larger index does not affect the linear
coefficient, even when it differs by an $n$th root of unity. -/
theorem linear_central {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ r c}
    {S : Set V} {a b : KPLeviClass B K → ℂ} (i : U) (D : C.CoefficientDescent B S a b)
    (h1 : KPMezoAssumptionOne n r c) :
    a (KPLeviClass.mk B (i.central n).rep) = a i.val := by
  have hp := (i.residual S).1.primary B S
  have hq := (i.central n).residual.1.primary B Set.univ
  exact (D.linear_fiber h1 hp hq ((i.central n).power.trans i.power.symm)).trans
    (congrArg a i.property.choose_spec.2.2)

end KPLeviClass.unipotentIndex

namespace KPTraceCoverData
open BaseChange
open NormalizedTwoCocycle.Extension (inl)
variable {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
variable (B)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "Y" => fun i : P => C.rationalLift (B.leviEmbedding K ((centralPowerIndex.rep i) ^ n))

/-- The cover test factors as its restriction to the selected places times the
anti-genuine unit off those places, on every family of lifts. -/
def HasOutsideUnit (S : Set V) (f : E → ℂ) : Prop :=
  ∀ x, f (C.datum.coverMap x) = C.datum.outsideUnit C.ε S x *
    f (C.datum.coverMap (C.datum.restrictIn S x))

/-- One finite family with the outside unit isolates every nonidentity unipotent
class against all powers in the central remainder, simultaneously for large `S`. -/
theorem exists_central_dual_tests (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      ∃ (f : U → E → ℂ), ∀ᶠ S : Finset V in atTop, ∀ j,
        kpTraceAntiGenuine κ C.ε (f j) ∧ IsCoverTestFunction π (f j) ∧
        C.HasOutsideUnit S (f j) ∧
        ∀ i, orbitalIntegral ((Y) i) (ν i) (f j) = if j.central n = i then 1 else 0 := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  intro ν hn hf
  have hs := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  choose f ha ht he using fun j : U => C.interpolate_powerOrbitalIntegrals B hr h1 hB
    (fun i : P => i.rep) centralPowerIndex.injective ν hn hf (Finsupp.single (j.central n) 1)
  obtain ⟨R, L, hR, hL, hb⟩ := exists_common_test_bounds ht
  refine ⟨f, ?_⟩
  filter_upwards [C.eventually_factor_outsideUnit R L hR hL] with S hs
  exact fun j => ⟨ha j, ht j, hs (f j) (ha j) (hb j), fun i => by rw [he, Finsupp.single_apply]⟩

/-- A sum identity on tests with the outside unit suffices for the primary
coefficient comparison for all sufficiently large sets of places. The smaller
centralizer comparison is needed only below the ambient matrix dimension. -/
theorem eventually_compare_of_central_sum (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      ∀ᶠ S : Finset V in atTop, ∀ {a b : KPLeviClass B K → ℂ} (D : C.CoefficientDescent B S a b)
        (z : P → ℂ), (∀ j : U, z (j.central n) ≠ 0) →
        (∀ f, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f → C.HasOutsideUnit S f →
          ∑' i : P, (b i.val - a (KPLeviClass.mk B i.rep)) * z i *
            orbitalIntegral ((Y) i) (ν i) f = 0) →
        (∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
          Module.finrank K (kpCoefficientAlgebra B x) < r ^ 2 →
          let H := kpLeviCoefficientCentralizer B x
          D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
            (unipotentOrbit B x)) →
        ∀ x, KPPrimaryLevi B x → a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace E := borel E
  intro ν hn hf
  obtain ⟨f, h⟩ := C.exists_central_dual_tests B hr h1 hB ν hn hf
  filter_upwards [h] with S hs
  intro a b D z hz hv hind x hx
  refine D.compare_of_smaller hr h1 (fun _ j => ?_) hind hx
  obtain ⟨ha, ht, hu, he⟩ := hs j
  have hj := hv (f j) ha ht hu
  rw [tsum_eq_single (j.central n), he, ite_eq_left rfl, mul_one, j.linear_central D h1] at hj
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hz j))).symm
  · intro i hi
    rw [he, ite_eq_right (Ne.symm hi), mul_zero]

end KPTraceCoverData
end Langlands.KazhdanPatterson
