import Langlands.Covering.KazhdanPatterson.KPRankTwoJointOrbitDifference
import Langlands.Covering.KazhdanPatterson.KPJointRestrictedOrbit
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter KTheory
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GeneralLinear (scalar)
open scoped Classical
open private normalize_conj from Langlands.Covering.KazhdanPatterson.KPTraceRestrictedOrbit
open private tail_finite from Langlands.Covering.KazhdanPatterson.KPJointRestrictedOrbit
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A : Type*} [CommGroup A] {n : ℕ}
local notation "C" => twistedCentralizer (MonoidHom.id _)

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
local notation "W" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D

/-- Factorization and unweighted matching on the common root orbit, with the
covering coordinates fixed by a representative of the rational power lift. -/
abbrev JointPowerComparison (S : Finset (FinitePlace K)) (x : RationalGL K r)
    (hy : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)))
    (z : D.RestrictedLocalCovers)
    (a : (∀ v : W, (L) (.inr v)) → ℂ) (d : (∀ v : W, (D.localCocycle (.inr v)).Extension) → ℂ)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ)
    (u : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension → ℂ)
    (F : H → ℂ) (U : M → ℂ) : Prop :=
  JointOrbitComparison S hr x (x ^ n)
    (fun t => a fun v => twistedOrbitFunction (MonoidHom.id _) ((B) (.inr v) x) id (t v))
    (fun t => d fun v => kpJointConjugate (D.localCocycle (.inr v)) ((B) (.inr v) x) (z (.inr v)) (t v))
    (fun v => twistedOrbitFunction (MonoidHom.id _) ((B) (.inl v) x) (f v))
    (fun v => kpTraceCoverOrbit (D.localCocycle (.inl v)) ((B) (.inl v) x) (z (.inl v)) (u v))
    (twistedOrbitFunction (MonoidHom.id _) (R x) F)
    (kpTraceProjectedOrbit D σ hσ hr hOpen hπ 1 x hy hg U)

/-- The same orbital coordinates work for every sufficiently large finite selection. -/
theorem jointPowerComparison_of_factored
    (hA : ∀ a : A, a ^ n = 1) {ε : A →* ℂˣ} {x : RationalGL K r}
    (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple (x ^ n))
    (hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)))
    (z : D.RestrictedLocalCovers) (hz : D.coverMap z = σ (x ^ n))
    {a : (∀ v : W, (L) (.inr v)) → ℂ} {d : (∀ v : W, (D.localCocycle (.inr v)).Extension) → ℂ}
    {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (ht : kpJointFactoredPair D hr ε a d f u F U)
    (ha : ∀ ν : ∀ v : W, Measure (LeftQuotient (C ((B) (.inr v) x))), (∀ v, (ν v).Regular) →
      (∀ v, ∀ g : (L) (.inr v), MeasurePreserving (rightTranslate _ g) (ν v) (ν v)) →
      (∏ v : W, (kpTracePlaceWeyl x (.inr v) : ℂ)) *
        (∫ t, a (fun v => twistedOrbitFunction (MonoidHom.id _) ((B) (.inr v) x) id (t v)) ∂Measure.pi ν) =
      (∏ v : W, (kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ)) *
        ∫ t, d (fun v => kpJointConjugate (D.localCocycle (.inr v)) ((B) (.inr v) x)
          (z (.inr v)) (t v)) ∂Measure.pi ν)
    (hm : ∀ v, kpTracePlaceMatch D (.inl v) x (z (.inl v)) (f v) (u v)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S →
      JointPowerComparison D σ hσ hr hOpen hπ S x hy hg z a d f u F U := by
  let S₀ := (eventually_cofinite.mp ht.2.2).toFinset
  obtain ⟨S₁,h₁⟩ := kpTraceUnitDet_exists (R x).val
  obtain ⟨S₂,h₂⟩ := kpTraceTailAgreement_exists D hA ε hy z (by rw [hz, hσ])
  let Z := kpTraceWeylSupport x hx ∪ kpTraceWeylSupport (x ^ n) hy
  refine ⟨(S₀ ∪ S₁) ∪ (S₂ ∪ Z), fun S hS => ?_⟩
  obtain ⟨h01,h2Z⟩ := Finset.union_subset_iff.mp hS
  obtain ⟨hs₀,hs₁⟩ := Finset.union_subset_iff.mp h01
  obtain ⟨hs₂,hsZ⟩ := Finset.union_subset_iff.mp h2Z
  have hd := h₁ S hs₁
  have htail := h₂ S hs₂
  have hnorm : (H).Normal := inferInstance
  have hout (v : FinitePlace K) (hv : v ∉ S) : (Sum.inl v : V) ∉ kpSelectedCoverPlaces S :=
    fun h => hv (Finset.inl_mem_disjSum.mp h)
  have hs (v : FinitePlace K) (hv : v ∉ S) := by
    exact of_not_not (fun hn => hv (hs₀ ((eventually_cofinite.mp ht.2.2).mem_toFinset.mpr hn)))
  have hp (w : V) : projection (D.localCocycle w) (z w) = ((B) w x) ^ n := by
    change (z w).right = _
    rw [← kpAdelicGLEval_projection_coverMap D, hz, hσ, kpAdelicGLEval_rational, ← map_pow]
    rfl
  refine ⟨hx,hy,(Finset.union_subset_iff.mp hsZ).1,(Finset.union_subset_iff.mp hsZ).2,?_,?_,
    fun ν hν => ha ν (fun v => (hν v).1) (fun v => (hν v).2),
    fun v _ ρ hρ => hm v ρ hρ.1 hρ.2⟩
  · intro g
    rw [twistedOrbitFunction_mk, MonoidHom.id_apply, ← normalize_conj,
      ht.1 _ (hnorm.conj_mem' _ (R x).property g),
      tail_finite S _ _ (fun v hv => (hs v hv).1 _ (hd.conj g _ (hout v hv))), ← mul_assoc]
    have he (w : V) : E w (g⁻¹ * (R x).val * g) = (E w g)⁻¹ * (B) w x * E w g := by
      change E w (g⁻¹ * AdelicGL.rational K r x * g) = _
      rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
      rfl
    simp only [he]
    rfl
  · intro g
    obtain ⟨y,hy'⟩ := kpNumberFieldAdelicProjection_surjective D g
    obtain ⟨l,rfl⟩ := D.coverMap_surjective y
    have he : ((kpTraceNormSplit hr).symm g).2 = kpSplitCentreQuotientProjection D hr (q (D.coverMap l)) := by
      rw [← hy']; rfl
    have hc : p (D.coverMap (l⁻¹ * z * l)) = g⁻¹ * (R x).val ^ n * g := by
      rw [map_mul D.coverMap, map_mul D.coverMap, map_inv D.coverMap, hz, map_mul, map_mul, map_inv, hσ, hy', map_pow]
      rfl
    have hmem : p (D.coverMap (l⁻¹ * z * l)) ∈ H := by
      rw [hc]
      exact hnorm.conj_mem' _ (Subgroup.pow_mem _ (R x).property _) _
    have hu (v : FinitePlace K) (hv : v ∉ S) :
        u v ((l⁻¹ * z * l) (.inl v)) =
          if E (.inl v) (g⁻¹ * (R x).val * g) ∈ (I) (.inl v) then 1 else 0 := by
      have hv' := hout v hv
      have hdet := (hd.pow n).conj g _ hv'
      rw [← hc, kpAdelicGLEval_projection_coverMap] at hdet
      refine ((hs v hv).2 _ hdet).trans ((htail _ hv' (l (.inl v))).trans ?_)
      rw [map_mul, map_mul, map_inv, ← hy',
        kpAdelicGLEval_projection_coverMap]
      have hR : E (.inl v) (R x).val = (B) (.inl v) x := kpAdelicGLEval_rational r (.inl v) x
      rw [hR]
    rw [he]
    refine (kpTraceProjectedOrbit_mk D σ hσ hr hOpen hπ 1 x hy hg U (q (D.coverMap l))).trans ?_
    rw [map_one, one_mul, ← hz, ← map_inv, ← map_mul, ← map_mul,
      ← map_inv, ← map_mul, ← map_mul, ht.2.1 _ hmem, tail_finite S _ _ hu, ← mul_assoc]
    congr 1
    congr 1
    · apply congrArg d
      funext v
      dsimp only
      rw [← hy', kpAdelicGLEval_projection_coverMap]
      exact (kpJointConjugate_mk _ hA (hp _) (l (.inr v))).symm
    · apply Finset.prod_congr rfl
      intro v _
      rw [← hy', kpAdelicGLEval_projection_coverMap]
      exact (kpTraceCoverOrbit_mk _ hA (hp _) (u v) (l (.inl v))).symm

end Langlands.KazhdanPatterson.RankTwoMoments
