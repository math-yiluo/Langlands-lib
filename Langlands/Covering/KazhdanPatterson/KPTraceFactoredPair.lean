import Langlands.Covering.KazhdanPatterson.KPTraceDeterminantCut
import Langlands.Covering.KazhdanPatterson.KPTracePlaceMatch

/-! # Comparison of factored tests with unit normalization on integral determinants -/


noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter KTheory
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A : Type*} [CommGroup A] {n : ℕ}
variable {K : Type} [Field K] [NumberField K] [NeZero n] {r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => kpSplitCentreQuotientProjection D hr

/-- Factorizations of both tests, with the normalization needed only on the unit determinant
locus at almost all places. -/
def kpTraceFactoredPair (ε : A →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, (D.localCocycle w).Extension → ℂ)
    (F : H → ℂ) (U : M → ℂ) : Prop :=
  (∀ a : G, F ((kpTraceNormSplit hr).symm a).2 = ∏ᶠ w, f w (E w a)) ∧
  (∀ a : D.RestrictedLocalCovers, U (q (D.coverMap a)) = ∏ᶠ w, u w (a w)) ∧
  ∀ᶠ w : V in cofinite,
    (∀ b : (L) w, kpTraceUnitDetAt w b → f w b = if b ∈ (I) w then 1 else 0) ∧
    (∀ b : (D.localCocycle w).Extension, kpTraceUnitDetAt w b.right → u w b = kpTraceTailUnit D ε w b)

private theorem select_places {Q : V → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S ⊇ S₀, ∀ w ∉ kpSelectedCoverPlaces S, Q w := by
  have hf := eventually_cofinite.mp h
  refine ⟨(hf.preimage Sum.inl_injective.injOn).toFinset, ?_⟩
  intro S hs w hw
  cases w with
  | inl v =>
    by_contra hn
    exact hw (Finset.inl_mem_disjSum.mpr (hs (Set.Finite.mem_toFinset _ |>.mpr hn)))
  | inr v => exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

set_option maxHeartbeats 1500000 in
/-- For factored tests it suffices to match each local orbital integral, without choosing a
uniform exceptional set of places for the rational elements. -/
theorem kpTraceFactoredPair.orbit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hA : ∀ a : A, a ^ n = 1) {ε : A →* ℂˣ} {x : RationalGL K r}
    (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple (x ^ n))
    (hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)))
    (z : D.RestrictedLocalCovers) (hz : D.coverMap z = σ (x ^ n))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, (D.localCocycle w).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (ht : kpTraceFactoredPair D hr ε f u F U)
    (hm : ∀ w, kpTracePlaceMatch D w x (z w) (f w) (u w))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    (∫ y, kpTraceProjectedOrbit D σ hσ hr hOpen hπ 1 x hy hg U y ∂b.orbital) =
      ∫ y, twistedOrbitFunction (MonoidHom.id _) (R x) F y ∂b.orbital := by
  obtain ⟨S₀,h₀⟩ := select_places ht.2.2
  obtain ⟨S₁,h₁⟩ := kpTraceUnitDet_exists (R x).val
  obtain ⟨S₂,h₂⟩ := kpTraceTailAgreement_exists D hA ε hy z (by rw [hz, hσ])
  let W := kpTraceWeylSupport x hx ∪ kpTraceWeylSupport (x ^ n) hy
  let S := (S₀ ∪ S₁) ∪ (S₂ ∪ W)
  have hs := h₀ S (Finset.subset_union_left.trans Finset.subset_union_left)
  have hd := h₁ S (Finset.subset_union_right.trans Finset.subset_union_left)
  have ha := h₂ S (Finset.subset_union_left.trans Finset.subset_union_right)
  let F' : H → ℂ := fun a => if kpTraceUnitDet S a.val then F a else 0
  let U' : M → ℂ := fun a => if kpTraceUnitDet S (P a).val then U a else 0
  have hf : twistedOrbitFunction (MonoidHom.id _) (R x) F =
      twistedOrbitFunction (MonoidHom.id _) (R x) F' := by
    funext y
    induction y using Quotient.inductionOn with
    | h a => exact (ite_eq_left (hd.conj a.val)).symm
  have hu : twistedOrbitFunction (MonoidHom.id _) (q (σ (scalar 1 * x ^ n))) U =
      twistedOrbitFunction (MonoidHom.id _) (q (σ (scalar 1 * x ^ n))) U' := by
    funext y
    induction y using Quotient.inductionOn with
    | h a =>
      rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply]
      dsimp only [U']
      symm
      apply ite_eq_left
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        map_one, one_mul]
      have hp : (P (q (σ (x ^ n)))).val = (R x).val ^ n := by
        rw [kpSplitCentreQuotientProjection_val_of_normOne D hr _ (by rw [hσ]; exact (R _).property),
          hσ, map_pow]
        rfl
      rw [hp]
      exact (hd.pow n).conj _
  have he : kpTraceProjectedOrbit D σ hσ hr hOpen hπ 1 x hy hg U =
      kpTraceProjectedOrbit D σ hσ hr hOpen hπ 1 x hy hg U' := by
    unfold kpTraceProjectedOrbit
    rw [hu]
  rw [hf, he]
  refine kpTrace_restricted_orbit D σ hσ hr hOpen hπ S hA ε hx hy hg z hz
    (Finset.subset_union_right.trans Finset.subset_union_right) ha
    (kpTraceCutLinear S f) (kpTraceCutCover S D ε u) (fun w hw _ => ite_eq_right hw)
    (fun w hw => funext fun _ => ite_eq_right hw) F' U' ?_ ?_ ?_ b
  · intro a
    dsimp only [F']
    rw [kpTraceUnitDet_normalize S D, ht.1]
    exact kpTraceCutLinear_product S f (fun w hw => (hs w hw).1) a
  · intro a
    dsimp only [U']
    rw [kpTraceUnitDet_projection, ht.2.1]
    exact kpTraceCutCover_product S D ε u (fun w hw => (hs w hw).2) a
  · intro w hw
    have hl : kpTraceCutLinear S f w = f w := funext fun _ => ite_eq_left hw
    have hc : kpTraceCutCover S D ε u w = u w := funext fun _ => ite_eq_left hw
    rw [hl, hc]
    exact hm w

end Langlands.KazhdanPatterson
