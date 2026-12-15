import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.BaseChange.WeylIntegrationFormula
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Covering.KazhdanPatterson.KPRankTwoKernelAverage

/-! # Integrating matched tests against a power-fibre character relation

The Weyl and orbit arguments of `KPRankTwoWeylPower` and `KPRankTwoOrbitTrace`
work in arbitrary rank with the torus Jacobian raised to that rank. -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.PowerTransfer

open MeasureTheory QuotientIntegration BaseChange
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula (orbitalIntegral)
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem transport_unique {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {T U : Subgroup G} (e : T = U) (hT : IsClosed (T : Set G))
    {μ : Measure G} {μT : Measure T} {μU : Measure U} [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    [μU.IsMulRightInvariant]
    {ν : Measure (LeftQuotient T)} {ν' : Measure (LeftQuotient U)}
    (hc : IsCompatible T μ μT ν) (hc' : IsCompatible U μ μU ν')
    (he : Measure.map Subtype.val μT = Measure.map Subtype.val μU) :
    transportOrbitalMeasure e ν = ν' := by
  subst U
  have h := (MeasurableEmbedding.subtype_coe hT.measurableSet).map_injective he
  subst μU
  exact IsCompatible.unique hT hc hc'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma root_centralizer {x y : GeneralLinear r F} (hy : IsRegularSemisimple y) (h : x ^ n = y) :
    glCentralizer y = glCentralizer x := by
  subst y
  exact glCentralizer_pow_of_regular hy

local notation "Δ" => kpWeylDiscriminantFactor

private lemma weight (T : WeylTorus F r) (x : T.val) :
    (T.integrationWeight x : ℂ) = ((Nat.card T.RationalWeylGroup : ℂ)⁻¹) * (Δ x.val : ℂ)^2 := by
  rw [WeylTorus.integrationWeight, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm, ← Complex.ofReal_pow, kpWeylDiscriminantFactor, Real.sq_sqrt (apply_nonneg _ _)]

section Weyl
variable [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]

set_option maxHeartbeats 1300000 in
theorem integral_of_fibres [CharZero F] [NeZero n] (power : KPWeylTorusPowerIntegralStatement)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] {f g : GeneralLinear r F → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ (y : GeneralLinear r F) (hy : IsRegularSemisimple y)
      (ν : Measure (LeftQuotient (glCentralizer y))), ν.Regular →
      (∀ a, MeasurePreserving (rightTranslate (glCentralizer y) a) ν ν) →
      (Δ y : ℂ)^2 * orbitalIntegral y ν g =
        ∑ᶠ (x : GeneralLinear r F) (hx : x ^ n = y), (Δ x : ℂ)^2 *
          orbitalIntegral x (transportOrbitalMeasure (root_centralizer hy hx) ν) f) :
    (∫ y, g y ∂μ) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ)^r * ∫ x, f x ∂μ := by
  let _ := LocalFieldTopology.generalLinear_t2Space F r
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F r
  obtain ⟨S, hS⟩ := WeylTorus.exists_isRepresentativeSet F r
  let _ (T : S) : LocallyCompactSpace T.val.val := T.val.isClosed_val.locallyCompactSpace
  let μT (T : S) : Measure T.val.val := Measure.haar
  obtain ⟨_, μC, ν, hc, hw⟩ := weylIntegrationFormula F r μ S hS μT (fun T => by
    dsimp [μT]; infer_instance)
  obtain ⟨_, hf', _, ef⟩ := hw f hf
  obtain ⟨_, hg', _, eg⟩ := hw g hg
  rw [eg, ef, ← tsum_mul_left]
  apply tsum_congr
  intro T
  have : (μT T).IsHaarMeasure := by dsimp [μT]; infer_instance
  refine power F r n T.val (μT T) _ _ (hf' T) (hg' T) (fun y hy => dite_eq_right hy) ?_
  intro y hy
  obtain ⟨_, _, hmy, hcy⟩ := hc T ⟨y, hy⟩
  dsimp only
  rw [dite_eq_left hy, weight, mul_assoc, h y.val hy _ hcy.regular hcy.right_invariant,
    mul_finsum]
  apply finsum_congr
  intro x
  rw [finsum_eq_dif, finsum_eq_if]
  by_cases hx : x ^ n = y.val
  swap
  · rw [dite_eq_right hx, ite_eq_right hx, mul_zero]
  rw [dite_eq_left hx, ite_eq_left hx]
  have he := root_centralizer hy hx
  have htx : x ∈ T.val.val := by
    rw [← T.val.glCentralizer_eq_of_regularPoint ⟨y, hy⟩, he, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff]
  have hx' : (⟨x, htx⟩ : T.val.val) ∈ T.val.regularPoints :=
    kpRegular_of_regular_pow (n := n) (hx.symm ▸ (show IsRegularSemisimple y.val from hy))
  obtain ⟨_, _, hmx, hcx⟩ := hc T ⟨⟨x, htx⟩, hx'⟩
  have eq := transport_unique he (isClosed_glCentralizer _) hcy hcx (hmy.trans hmx.symm)
  rw [eq, dite_eq_left htx, dite_eq_left hx', weight, mul_assoc]

end Weyl

open TraceFormula (twistedOrbitalIntegral twistedOrbitFunction twistedOrbitFunction_mk)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap)
open RankTwoMatching (kernel_average average_covariant average_product)
attribute [local instance] trivialCoefficientAction
local notation "L" => GeneralLinear r F
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma linear_orbit (f θ : L → ℂ) (x : L) (ν : Measure (LeftQuotient (glCentralizer x)))
    (hθ : ∀ u, θ (u⁻¹ * x * u) = θ x) :
    orbitalIntegral x ν (fun t => θ t * f t) = θ x * orbitalIntegral x ν f := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | _ u => exact congrArg (· * f (u⁻¹ * x * u)) (hθ u)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma cover_orbit (G : CentralTwoCocycle L (rootsOfUnity n F))
    (g : L → ℂ) (ft Θ : G.Extension → ℂ) (C : ℂ) (y : L)
    (ν : Measure (LeftQuotient (glCentralizer y))) (δ : G.Extension) (hδ : projection G δ = y)
    (hg : ∀ u : G.Extension, g (projection G (u⁻¹ * δ * u)) = C * Θ δ * ft (u⁻¹ * δ * u)) :
    orbitalIntegral y ν g = C * Θ δ * coverOrbitalIntegral G y δ ν ft := by
  unfold orbitalIntegral twistedOrbitalIntegral coverOrbitalIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have he := hg (sectionMap G (Quotient.out q))
  rw [map_mul, map_mul, map_inv, projection_sectionMap, hδ] at he
  refine Eq.trans ?_ he
  exact (congrArg (twistedOrbitFunction (MonoidHom.id L) y g) (Quotient.out_eq q)).symm

variable (hn : (n : F) ≠ 0) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" => K.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn K H c
local notation "R" => kpTwistedStarLiftRatio hn K H c

private lemma change_star (x t : L) (ht : t ^ n = x ^ n)
    (ν : Measure (LeftQuotient (glCentralizer (x ^ n))))
    (ft : (G).Extension → ℂ) (ha : ∀ z u, ft (inl G z * u) = (ε.val z : ℂ)⁻¹ * ft u) :
    (ε.val (R x t) : ℂ) * coverOrbitalIntegral G (x ^ n) (S x) ν ft =
      coverOrbitalIntegral G (x ^ n) (S t) ν ft := by
  let z : Subgroup.center (G).Extension := ⟨inl G (R x t), (G).inl_mem_center _⟩
  have he : S x = z.val * S t := by
    change S x = inl G (R x t) * S t
    let v := S x * (S t)⁻¹
    have hv : v.right = 1 := by
      change projection G (S x * (S t)⁻¹) = 1
      rw [map_mul, map_inv, projection_kpTwistedStarMap, projection_kpTwistedStarMap, ht, mul_inv_cancel]
    have hv' : inl G (R x t) = v := by
      change inl G v.left = v
      conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap G v, hv]
      exact (mul_one _).symm
    rw [hv', show v = S x * (S t)⁻¹ from rfl, inv_mul_cancel_right]
  rw [he, coverOrbitalIntegral_center_mul G _ z _ _ ft _ (ha (R x t)),
    mul_inv_cancel_left₀ (Units.ne_zero _)]

set_option maxHeartbeats 1500000 in
theorem orbit_fibre (f θ g : L → ℂ) (ft Θ : (G).Extension → ℂ) (C : ℂ)
    (ha : ∀ z u, ft (inl G z * u) = (ε.val z : ℂ)⁻¹ * ft u)
    (hm : ∀ t : L, IsRegularSemisimple (t ^ n) → KPHeckeIntegralIdentity G f ft t (S t))
    (hθ : ∀ t : L, IsRegularSemisimple t → ∀ u, θ (u⁻¹ * t * u) = θ t)
    (hg : ∀ δ : (G).Extension, IsRegularSemisimple (projection G δ) → ∀ u : (G).Extension,
      g (projection G (u⁻¹ * δ * u)) = C * Θ δ * ft (u⁻¹ * δ * u))
    (hs : ∀ δ : (G).Extension, IsRegularSemisimple (projection G δ) →
      (¬ ∃ x : L, x ^ n = projection G δ) → Θ δ = 0)
    (hl : ∀ x : L, IsRegularSemisimple (x ^ n) → C * ((Δ (x ^ n) : ℂ) * Θ (S x)) =
      ∑ᶠ (t : L) (_ : t ^ n = x ^ n), (Δ t : ℂ) * θ t * (ε.val (R x t) : ℂ))
    (y : L) (hy : IsRegularSemisimple y) (ν : Measure (LeftQuotient (glCentralizer y)))
    (hr : ν.Regular) (hi : ∀ a, MeasurePreserving (rightTranslate (glCentralizer y) a) ν ν) :
    (Δ y : ℂ)^2 * orbitalIntegral y ν g =
      ∑ᶠ (t : L) (ht : t ^ n = y), (Δ t : ℂ)^2 *
        orbitalIntegral t (transportOrbitalMeasure (root_centralizer hy ht) ν) (fun u => θ u * f u) := by
  by_cases hx : ∃ x : L, x ^ n = y
  swap
  · have hd := projection_sectionMap G y
    have hreg : IsRegularSemisimple (projection G (sectionMap G y)) := by rw [hd]; exact hy
    rw [cover_orbit G g ft Θ C y ν _ hd (hg _ hreg), hs _ hreg (by rw [hd]; exact hx),
      mul_zero, zero_mul, mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    rw [finsum_eq_dif, dite_eq_right (fun ht => hx ⟨t, ht⟩)]
  obtain ⟨x, rfl⟩ := hx
  have hd := projection_kpTwistedStarMap hn K H c x
  rw [cover_orbit G g ft Θ C _ ν _ hd (hg _ (by rw [hd]; exact hy))]
  let A := coverOrbitalIntegral G (x ^ n) (S x) ν ft
  rw [show (Δ (x ^ n) : ℂ)^2 * (C * Θ (S x) * A) =
      C * ((Δ (x ^ n) : ℂ) * Θ (S x)) * ((Δ (x ^ n) : ℂ) * A) by ring,
    hl x hy, finsum_mul]
  apply finsum_congr
  intro t
  rw [finsum_eq_if, finsum_eq_dif]
  by_cases ht : t ^ n = x ^ n
  swap
  · rw [ite_eq_right ht, dite_eq_right ht, zero_mul]
  rw [ite_eq_left ht, dite_eq_left ht]
  have hreg : IsRegularSemisimple (t ^ n) := by rw [ht]; exact hy
  let e := root_centralizer hy ht
  have hm' := hm t hreg _ (transportOrbitalMeasure_regular e hr) (transportOrbitalMeasure_right e hi)
  rw [ht, coverOrbitalIntegral_transport G e] at hm'
  rw [linear_orbit f θ t _ (hθ t (kpRegular_of_regular_pow hreg))]
  calc
    _ = (Δ t : ℂ) * θ t * ((Δ (x ^ n) : ℂ) * ((ε.val (R x t) : ℂ) * A)) := by ring
    _ = _ := by
      dsimp only [A]
      rw [change_star hn K H c ε x t ht ν ft ha, hm']
      ring

/-- Orbital matching for the anti-genuine average of a covering function. -/
def AveragedMatch [Fintype (rootsOfUnity n F)] (f : L → ℂ) (ft : (G).Extension → ℂ) : Prop :=
  ∀ t : L, IsRegularSemisimple (t ^ n) → KPHeckeIntegralIdentity G f
    (fun y => (Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ *
      ∑ a, (ε.val a : ℂ) * ft (inl G a * y)) t (S t)

set_option maxHeartbeats 1500000 in
/-- The factor on the ordinary integral is the power Jacobian on the torus. -/
theorem integral_transfer [CharZero F] [NeZero n] [Fintype (rootsOfUnity n F)]
    (power : KPWeylTorusPowerIntegralStatement)
    [MeasurableSpace L] [BorelSpace L] [MeasurableSpace (G).Extension]
    [StandardBorelSpace (G).Extension] [MeasurableMul (G).Extension]
    (hp : Measurable (projection G)) (μ : Measure (G).Extension) [μ.IsMulLeftInvariant]
    [(μ.map (projection G)).IsHaarMeasure]
    (f θ : L → ℂ) (ft Θ : (G).Extension → ℂ) (C : ℂ)
    (hf : Integrable (fun x => θ x * f x) (μ.map (projection G)))
    (ht : Integrable (fun u => ft u * Θ u) μ)
    (hm : AveragedMatch hn K H c ε f ft)
    (hθ : ∀ t : L, IsRegularSemisimple t → ∀ u, θ (u⁻¹ * t * u) = θ t)
    (hΘ : ∀ δ : (G).Extension, IsRegularSemisimple (projection G δ) → ∀ u : (G).Extension,
      ∀ a, Θ (inl G a * (u⁻¹ * δ * u)) = (ε.val a : ℂ) * Θ δ)
    (hs : ∀ δ : (G).Extension, IsRegularSemisimple (projection G δ) →
      (¬ ∃ x : L, x ^ n = projection G δ) → Θ δ = 0)
    (hl : ∀ x : L, IsRegularSemisimple (x ^ n) → C * ((Δ (x ^ n) : ℂ) * Θ (S x)) =
      ∑ᶠ (t : L) (_ : t ^ n = x ^ n), (Δ t : ℂ) * θ t * (ε.val (R x t) : ℂ)) :
    C * (∫ u, ft u * Θ u ∂μ) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ)^r *
      ∫ x, θ x * f x ∂μ.map (projection G) := by
  let _ := LocalFieldTopology.generalLinear_t2Space F r
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F r
  obtain ⟨g, hg, he, hv⟩ := kernel_average G hp μ _ ht
  rw [← he, ← integral_const_mul]
  let φ := fun y => (Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ *
    ∑ a, (ε.val a : ℂ) * ft (inl G a * y)
  apply integral_of_fibres (n := n) power _ hf (hg.const_mul C)
  apply orbit_fibre hn K H c ε f θ _ φ Θ C (average_covariant G ε.val ft) hm hθ _ hs hl
  intro δ hδ u
  rw [hv, average_product G ε.val ft Θ _ _ (hΘ δ hδ u), mul_assoc C]

end Langlands.KazhdanPatterson.PowerTransfer
