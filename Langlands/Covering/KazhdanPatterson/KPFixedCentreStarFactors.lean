import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestProduct
import Langlands.Covering.KazhdanPatterson.KPTraceUnitRootSums
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent

/-! # Geometric comparison for products with the local star corrections -/
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)
open MeasureTheory JacquetLanglands GeneralLinear Global TraceFormula BaseChange QuotientIntegration
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity NumberField
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

namespace KPTraceCoverData
open NormalizedTwoCocycle.Extension (projection projection_surjective projection_sectionMap sectionMap)

private theorem corrected_orbit {M A : Type} [Group M] [CommGroup A]
    [TopologicalSpace M] [IsTopologicalGroup M] (σ : CentralTwoCocycle M A)
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (hp : IsLocalHomeomorph (projection σ)) {n : ℕ} (hA : ∀ a : A, a ^ n = 1)
    (x : M) (a b : A) (z : σ.Extension)
    (hz : z = inl σ a * (inl σ b * kpNthPowerLift σ n x))
    {f : σ.Extension → ℂ} (hf : Continuous f) :
    ∃ U : LeftQuotient (twistedCentralizer (MonoidHom.id _) x) → ℂ, Continuous U ∧
      ∀ g, U (leftQuotientMap _ g) = f ((sectionMap σ g)⁻¹ * z * sectionMap σ g) := by
  have h (g : M) (hg : g ∈ twistedCentralizer (MonoidHom.id _) x) :
      Commute (sectionMap σ g) z := by
    change g⁻¹ * x * g = x at hg
    have hc (d : A) : Commute (sectionMap σ g) (inl σ d) :=
      Subgroup.mem_center_iff.mp (σ.inl_mem_center d) _
    rw [hz]
    refine (hc _).mul_right ((hc _).mul_right ?_)
    have he := pow_eq_kpNthPowerLift σ hA ((sectionMap σ g)⁻¹ * sectionMap σ x * sectionMap σ g)
    rw [map_mul, map_mul, map_inv, projection_sectionMap, projection_sectionMap, hg] at he
    have eq := conj_pow (a := (sectionMap σ g)⁻¹) (b := sectionMap σ x) (i := n)
    rw [inv_inv] at eq
    rw [eq] at he
    exact (inv_mul_eq_iff_eq_mul.mp (show (sectionMap σ g)⁻¹ *
      (kpNthPowerLift σ n x * sectionMap σ g) = kpNthPowerLift σ n x by rw [← mul_assoc]; exact he)).symm
  refine ⟨coverOrbitFunction σ x z h f, ?_, fun _ => rfl⟩
  have hq := hp.isOpenMap.isQuotientMap hp.continuous (projection_surjective σ)
  rw [(leftQuotient_isOpenQuotientMap (twistedCentralizer (MonoidHom.id M) x)).isQuotientMap.continuous_iff,
    hq.continuous_iff]
  change Continuous (fun y : σ.Extension =>
    f ((sectionMap σ (projection σ y))⁻¹ * z * sectionMap σ (projection σ y)))
  simp only [sectionMap_inv_mul_mul_eq_of_projection]
  exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
local notation "I" => KTheory.NumberFieldPlace K
local notation "B" => fun (x : RationalGL K r) (v : I) => baseChange K (KTheory.placeCompletion K v) r x
local notation "T" => fun (x : RationalGL K r) (v : I) => glCentralizer (B x v)
local notation "O" => fun (x : RationalGL K r) => ∀ v : I, LeftQuotient (T x v) → ℂ
local notation "D" => C.datum
local notation "ρ" => C.rationalLift
local notation "E" => (C.datum.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D ρ
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "L" => fun v : I => GeneralLinear r (KTheory.placeCompletion K v)
local notation "M" => fun v : I => (D).localCocycle v
local notation "j" => fun v : P =>
  (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm

/-- The correcting signs at infinity complete the finite signs to a reciprocal
family. The weighted identity is imposed pointwise on the conjugates. -/
def HasInfiniteStarMatching (f : ∀ v : I, L v → ℂ) (u : ∀ v : I, (M v).Extension → ℂ) : Prop :=
  ∀ (x : RationalGL K r), IsRegularElliptic (x ^ n) →
    ∃ s : NumberField.InfinitePlace K → rootsOfUnity n K,
      (∏ᶠ v, kpTraceSignFamily x s v) = 1 ∧
      ∀ w : NumberField.InfinitePlace K, ∀ g : L (.inr w),
        let v : I := .inr w
        let z := inl (M v) (kpTraceDeterminantCorrection hζ c x v) *
          (inl (M v) (s w) * kpTraceLocalPower D x v)
        (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * u v ((sectionMap (M v) g)⁻¹ * z * sectionMap (M v) g) =
          (kpTraceInfiniteWeyl x w : ℂ) * f v (g⁻¹ * B x v * g)

private theorem finite_conj (v : P) (g : GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion)
    (z : (M (.inl v)).Extension) (y : (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension)
    (h : j v z = y) :
    (sectionMap (M (.inl v)) g)⁻¹ * z * sectionMap (M (.inl v)) g =
      (j v).symm ((sectionMap (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) g)⁻¹ * y *
        sectionMap (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ) g) := by
  let t := sectionMap (M (.inl v)) g
  let τ := kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
  have he : projection τ (j v t) = g := by
    change (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ (j v t)).right = _
    rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
    rfl
  apply (j v).injective
  rw [map_mul, map_mul, map_inv, h, MulEquiv.apply_symm_apply]
  have heq := sectionMap_inv_mul_mul_eq_of_projection τ (j v t) y
  rw [he] at heq
  exact heq.symm

set_option maxHeartbeats 4200000 in
theorem compare_of_test_products (hr : 0 < r) {Y : Finset P}
    {f : ∀ v : I, L v → ℂ} {u : ∀ v : I, (M v).Extension → ℂ}
    (hm : C.HasFiniteMatching Y (fun v => f (.inl v)) (fun v => u (.inl v) ∘ (j v).symm))
    {v : P} (hv : v ∈ Y) (hi : C.HasInfiniteStarMatching f u)
    (hf : ∀ v, Continuous (f v)) (hu : ∀ v, @Continuous _ _ (C.topology v) _ (u v)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
      {μ : Measure E} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure G}, μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {V U : ℂ},
      kpTraceFiniteExpansion Δ R ν s.cut V → kpTraceFiniteExpansion Γ ((q).comp ρ) μ t.cut U →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      IsLinearProduct s.full f → IsCoverProduct D t.full u → U = V := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ μ _ _ ν hμ s t V U hV hU hanti hs ht
  refine C.compare_of_orbit_products hr hm hv hμ s t hV hU hanti (hs.support (.inl v)) ?_
  intro x hx
  obtain ⟨a, ha, he⟩ := hi x hx
  obtain ⟨z, hz, hz', hfin⟩ := kpTraceStarFamily_of_product C x hx.1 a ha
  have hA (b : rootsOfUnity n K) : b ^ n = 1 := Subtype.ext b.property
  choose F hF hF' using fun v : I => corrected_orbit (M v) (C.proj v) hA (B x v)
    (kpTraceDeterminantCorrection hζ c x v) (kpTraceSignFamily x a v) (z v) (hz' v) (hu v)
  let J : O x := fun v => twistedOrbitFunction (MonoidHom.id _) (B x v) (f v)
  have hJ (v : I) : Continuous (J v) := by
    rw [(leftQuotient_isOpenQuotientMap (T x v)).isQuotientMap.continuous_iff]
    exact (hf v).comp ((continuous_inv.mul continuous_const).mul continuous_id)
  refine ⟨F, J, ⟨?_, ?_⟩, ?_, hs.orbit hr x (fun v => (hJ v).measurable) (fun _ _ => rfl)⟩
  · intro w g
    refine ⟨?_, rfl⟩
    refine (hF' (.inl w) g).trans ?_
    exact congrArg (u (.inl w)) (finite_conj C w g _ _ (hfin w))
  · intro w ξ _ _
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    induction y using Quotient.inductionOn with
    | h g =>
      change _ * F (.inr w) (leftQuotientMap _ g) = _
      rw [hF', hz']
      exact he w g
  · intro hg
    exact ht.orbit ρ C.levels C.proj hρ hr x hx.1 hg hz (fun v => (hF v).measurable) hF'

end KPTraceCoverData
end Langlands.KazhdanPatterson
