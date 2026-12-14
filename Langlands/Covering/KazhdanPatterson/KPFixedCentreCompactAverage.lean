import Langlands.Covering.KazhdanPatterson.KPTraceGeometricComparison

/-! # Compact support on closed orbits after full central averaging -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter BaseChange MeasureTheory QuotientIntegration Global TraceFormula JacquetLanglands
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
section General
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {Γ : Subgroup G}
local notation "Z" => Subgroup.center G
local notation "Λ" => Γ.subgroupOf (Subgroup.center G)

/-- The full average restricted to the orbit has compact support modulo the
centralizer. -/
def KPTraceCentralTest.CompactOnOrbit (t : KPTraceCentralTest Γ) (δ : G) : Prop :=
  HasCompactSupport (twistedOrbitFunction (MonoidHom.id _) δ t.full)

variable [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [DiscreteTopology Γ]

/-- Only finitely many rational scalar translates of the compact cutoff
average meet a fixed orbit. -/
theorem KPTraceCentralTest.compactOnOrbit (t : KPTraceCentralTest Γ)
    (σ : RationalGL K r →* G) (A : Subgroup Kˣ)
    (hr : 0 < r) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (hA : ∀ a : Kˣ, a ∈ A ↔ σ (scalar a) ∈ Z)
    (p : G →* Ideles K) (hp : Continuous p)
    (he : ∀ a : Kˣ, p (σ (scalar a)) = diagonalUnits K (a ^ r))
    (δ : G) (hδ : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) δ)) :
    t.CompactOnOrbit δ := by
  let := t.invariant
  let := t.finite
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  have hz : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let e := kpTraceRationalScalarEquiv Γ σ A hr hi hΓ hA
  let b := fun a : Λ => (e.symm a).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have he' (a : Λ) : p ((Z).subtype a.val) = diagonalUnits K (b a ^ r) := by
    rw [← he]
    exact congrArg p (congrArg (fun z : Λ => z.val.val) (e.apply_symm_apply a).symm)
  have hf : HasCompactSupport t.cut :=
    (kpTraceCutoffAverage_compact Λ (Z).subtype t.ω t.μ continuous_subtype_val
      t.continuous_char t.cutoff t.continuous t.compact).2
  have hfin := kpTrace_finite_scalar_translates Λ (Z).subtype hr.ne' p hp b hb he' δ hf
  let u := fun a : Λ => twistedOrbitFunction (MonoidHom.id _) δ (fun g => t.cut (a.val.val * g))
  have hu (a : Λ) : HasCompactSupport (u a) := by
    let j := twistedOrbitHomeomorph (ContinuousMulEquiv.refl G) δ hδ.isLocallyClosed
    let f := t.cut ∘ Homeomorph.mulLeft a.val.val
    have heq : u a = f ∘ Subtype.val ∘ j := by
      funext y
      induction y using Quotient.inductionOn with
      | h x => rfl
    rw [heq]
    exact ((hf.comp_homeomorph (Homeomorph.mulLeft a.val.val)).comp_isClosedEmbedding
      hδ.isClosedEmbedding_subtypeVal).comp_homeomorph j
  have heq : twistedOrbitFunction (MonoidHom.id _) δ t.full = ∑ a ∈ hfin.toFinset, u a := by
    funext y
    rw [Finset.sum_apply]
    induction y using Quotient.inductionOn with
    | h x =>
      trans ∑' a, u a (Quotient.mk _ x)
      · exact (kpTraceCutoffAverage_sum Λ (Z).subtype t.ω t.μ hz.isClosedEmbedding_subtypeVal
          (fun a => a.val.property) t.continuous_char (fun a => t.trivial _ a.property)
          t.cutoff t.continuous t.compact (x⁻¹ * δ * x)).2.symm
      · apply tsum_eq_sum
        intro a ha
        by_contra hn
        apply ha
        rw [Set.Finite.mem_toFinset]
        exact ⟨x, hn⟩
  rw [CompactOnOrbit, heq]
  exact HasCompactSupport.finset_sum fun a _ => hu a
end General

local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r

theorem KPTraceCentralTest.compact_linear (hr : 0 < r) [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (s : KPTraceCentralTest Δ)
    (x : RationalGL K r) (hx : IsRegularSemisimple x) :
    HasCompactSupport (twistedOrbitFunction (MonoidHom.id _) (R x) s.full) := by
  let := kpTraceNormOneRational_discrete K r
  exact s.compactOnOrbit R ⊤ hr kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
    (fun a => iff_of_true (Subgroup.mem_top _) (kpTraceNormOneEmbedding_center a))
    (kpTraceNormOneDet K r) kpTraceNormOneDet_continuous kpTraceNormOneDet_scalar (R x)
    (isClosed_normOneRationalConjugacyOrbit K r hr.ne' x hx (R x) rfl)

section Cover
variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : 0 < r)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr.ne'
local notation "p" => kpNumberFieldAdelicProjection D
include hA in
/-- The good covered integrand has compact support on the linear orbit space. -/
theorem KPTraceCentralTest.compact_projected :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] (t : KPTraceCentralTest Γ)
      (x : RationalGL K r) (hx : IsRegularElliptic (x ^ n))
      (hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n))),
      HasCompactSupport (kpTraceProjectedOrbit D σ hσ hr.ne' hOpen hπ 1 x hx.1 hg t.full) := by
  intro _ _ t x hx hg
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr.ne' hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr.ne'
  obtain ⟨hcomp, hclosed⟩ := kpSplitCentreRational_compact_closed D σ hσ hOpen hπ hr.ne' hA (x ^ n) hx
  unfold kpTraceProjectedOrbit
  apply HasCompactSupport.comp_homeomorph
  rw [map_one, one_mul]
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr.ne'
  refine t.compactOnOrbit ((q).comp σ) (kpTraceRationalCentralScalars σ) hr
    (kpTraceSplitEmbedding_injective D σ hσ hr.ne') (kpTraceSplitEmbedding_range D σ) ?_
    ((kpTraceNormOneDet K r).comp (kpSplitCentreQuotientProjection D hr.ne'))
    (kpTraceNormOneDet_continuous.comp hq.continuous) (kpTraceSplitDet_scalar D σ hσ hr.ne')
    _ hclosed
  intro a
  exact (kpTraceSplit_center_iff D hr.ne' hOpen hπ hA (σ (scalar a))).symm
end Cover

end Langlands.KazhdanPatterson
