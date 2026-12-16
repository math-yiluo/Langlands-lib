import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity
import Langlands.BaseChange.OrdinaryOrbitalRegularNeighborhood
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Realizing the local star matching difference by an ordinary test -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Topology _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula (orbitalIntegral twistedOrbitFunction twistedOrbitalIntegral)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open HarmonicAnalysis
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
local notation "G" => GeneralLinear r F
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

/-- Pull a covered test back along the corrected star, cutting off the projected
argument in a clopen part of the regular semisimple locus. -/
def kpSectionStarCutoff (B : Set G) (hb : IsClopen B) (hr : ∀ y ∈ B, IsRegularSemisimple y)
    (ft : @SchwartzBruhat (τ).Extension D.topology) : SchwartzBruhat G := by
  let := D.topology
  have := LocalFieldTopology.generalLinear_t2Space F r
  let C := (projection (τ) '' tsupport ft) ∩ B
  have hC : IsCompact C := (ft.hasCompactSupport.image D.continuous_projection).inter_right hb.isClosed
  have hK := kpRegularPowerCompactness (NeZero.ne n) C hC (fun y h => hr y h.2)
  refine ⟨fun x => if x ^ n ∈ B then ft ((S) x) else 0,
    (IsLocallyConstant.iff_eventually_eq _).mpr ?_, HasCompactSupport.intro hK ?_⟩
  · intro x
    by_cases hx : x ^ n ∈ B
    · have hc := kpRegularStarContinuity hn κ H c D x (hr _ hx)
      filter_upwards [(continuous_pow n).continuousAt (hb.isOpen.mem_nhds hx),
        hc.eventually (ft.locallyConstant.eventually_eq _)] with y hy he
      rw [ite_eq_left (show y ^ n ∈ B from hy), ite_eq_left hx, he]
    · filter_upwards [(continuous_pow n).continuousAt (hb.isClosed.isOpen_compl.mem_nhds hx)] with y hy
      rw [ite_eq_right (show y ^ n ∉ B from hy), ite_eq_right hx]
  · intro x hx
    split_ifs with hy
    · by_contra h
      exact hx ⟨⟨(S) x, subset_tsupport ft h, projection_kpTwistedStarMap hn κ H c x⟩, hy⟩
    · rfl

omit [CharZero F] in
private theorem integrable_regular_orbit {x : G} (hx : IsRegularSemisimple x)
    (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν] (g : SchwartzBruhat G) :
    Integrable (twistedOrbitFunction (MonoidHom.id G) x g) ν := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  have hc : Continuous (twistedOrbitFunction (MonoidHom.id G) x g) := by
    rw [regularSemisimpleOrbitFunction_eq_comp x hx]
    exact g.continuous.comp (continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph x hx).continuous)
  exact hc.integrable_of_hasCompactSupport
    (hasCompactSupport_regularSemisimpleOrbitFunction x hx g.hasCompactSupport)

omit [CharZero F] in
private theorem orbital_sub {x : G} (hx : IsRegularSemisimple x)
    (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν] (g f : SchwartzBruhat G) (a b : ℂ) :
    orbitalIntegral x ν (a • g - b • f : SchwartzBruhat G) =
      a * orbitalIntegral x ν g - b * orbitalIntegral x ν f := by
  have he : twistedOrbitFunction (MonoidHom.id G) x (a • g - b • f : SchwartzBruhat G) =
      fun q => a * twistedOrbitFunction (MonoidHom.id G) x g q -
        b * twistedOrbitFunction (MonoidHom.id G) x f q := by
    funext q
    induction q using Quotient.inductionOn with | h u => rfl
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [he, integral_sub ((integrable_regular_orbit hx ν g).const_mul a)
      ((integrable_regular_orbit hx ν f).const_mul b), integral_const_mul, integral_const_mul]

/-- Near each point whose power is regular semisimple, both Weyl factors can be
frozen and the difference of the two sides is an ordinary orbital integral. -/
theorem exists_kpSectionStarDifference (f : SchwartzBruhat G)
    (ft : @SchwartzBruhat (τ).Extension D.topology) {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    ∃ g : SchwartzBruhat G, ∀ᶠ y in 𝓝 x, IsRegularSemisimple (y ^ n) ∧
      ∀ (ν : Measure (Q y)) [IsFiniteMeasureOnCompacts ν],
      orbitalIntegral y ν g =
        (kpWeylDiscriminantFactor (y ^ n) : ℂ) * coverOrbitalIntegral (τ) y ((S) y) ν ft -
        (kpWeylDiscriminantFactor y : ℂ) * orbitalIntegral y ν f := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨B, hB, hxB, hsep⟩ :=
    exists_isClopen_mem_of_isOpen (isOpen_separable_polynomialOfCoefficients (F := F) r)
      ((isRegularSemisimple_iff_separable_coefficients (x ^ n)).mp hx)
  have hr : ∀ z ∈ coefficients ⁻¹' B, IsRegularSemisimple z :=
    fun z hz => (isRegularSemisimple_iff_separable_coefficients z).mpr (hsep hz)
  have hb := hB.preimage continuous_coefficients
  let g := kpSectionStarCutoff hn κ H c D _ hb hr ft
  refine ⟨(kpWeylDiscriminantFactor (x ^ n) : ℂ) • g - (kpWeylDiscriminantFactor x : ℂ) • f, ?_⟩
  filter_upwards [(continuous_pow n).continuousAt (hb.isOpen.mem_nhds hxB),
    (kpWeylFactor_regular (kpRegular_of_regular_pow hx)).2,
    ((continuous_pow n).tendsto x).eventually (kpWeylFactor_regular hx).2] with y hy h1 h2
  have hy' := hr (y ^ n) hy
  refine ⟨hy', ?_⟩
  intro ν _
  have he : orbitalIntegral y ν g = coverOrbitalIntegral (τ) y ((S) y) ν ft := by
    apply integral_congr_ae
    filter_upwards with q
    have heq := congrArg (twistedOrbitFunction (MonoidHom.id G) y g) (Quotient.out_eq q).symm
    refine heq.trans ?_
    let u := q.out
    change (if (u⁻¹ * y * u) ^ n ∈ coefficients ⁻¹' B then ft ((S) (u⁻¹ * y * u)) else 0) = _
    have hp : (u⁻¹ * y * u) ^ n = u⁻¹ * y ^ n * u := by
      simpa only [inv_inv] using (conj_pow (a := u⁻¹) (b := y) (i := n))
    rw [ite_eq_left (by rw [hp, Set.mem_preimage, coefficients_conj]; exact hy),
      kpTwistedStarMap_conj]
  rw [orbital_sub (kpRegular_of_regular_pow hy'), he, h1, h2]

end Langlands.KazhdanPatterson
