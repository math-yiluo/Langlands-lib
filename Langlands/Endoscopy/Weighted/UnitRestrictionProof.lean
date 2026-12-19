import Langlands.Endoscopy.Weighted.UnitRestriction
import Langlands.Analysis.Local.QuotientCompactOpenDescent

/-! # Restriction of the twisted unit integral to a connected centralizer: proof

The integral over `S \ G` is computed through the compact open subgroup `K` of the twisted unit
by `IsCompatible.integral_descend_eq_of_compactOpen`. The average over `K` of the integrand at
`j(d)` is the restricted integrand at `d`, because the twisted coset `K b` is stable under
conjugation by `K`, the character is trivial on `K`, the weight is right `K`-invariant and `K` has
mass one. The outer coefficient is the reciprocal mass of `j⁻¹(K)`, which is one. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction Topology

universe u v w l

/-- The twisted coset `K b` of a twisted unit is stable under conjugation by `K`, since
`κ⁻¹ (k b) κ = κ⁻¹ k (b κ)` and `b κ ∈ b K = K b`. -/
theorem TwistedUnit.conj_mem_iff {G : Type u} {Y : Type v} [Group G] [TopologicalSpace G]
    {B : TwistedSpace G Y} (U : TwistedUnit B) {κ : G} (hκ : κ ∈ U.K) (p : Y) :
    B.conj κ p ∈ (fun k => B.left k U.origin) '' (U.K : Set G) ↔
      p ∈ (fun k => B.left k U.origin) '' (U.K : Set G) := by
  have key : ∀ x ∈ U.K, ∀ q ∈ (fun k => B.left k U.origin) '' (U.K : Set G),
      B.conj x q ∈ (fun k => B.left k U.origin) '' (U.K : Set G) := by
    rintro x hx _ ⟨k, hk, rfl⟩
    have hr : B.right U.origin x ∈ (fun k => B.left k U.origin) '' (U.K : Set G) := by
      rw [U.normalizes]
      exact ⟨x, hx, rfl⟩
    obtain ⟨k', hk', e⟩ := hr
    refine ⟨x⁻¹ * k * k', U.K.mul_mem (U.K.mul_mem (U.K.inv_mem hx) hk) hk', ?_⟩
    change B.left (x⁻¹ * k * k') U.origin = B.right (B.left x⁻¹ (B.left k U.origin)) x
    rw [← B.mul_left, B.commute, ← e, ← B.mul_left]
  constructor
  · intro h
    have h' := key κ⁻¹ (U.K.inv_mem hκ) _ h
    rwa [← B.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, B.one_left,
      B.right_one] at h'
  · exact key κ hκ p

/-- The characteristic function of the twisted coset is invariant under conjugation by `K`. -/
theorem TwistedUnit.test_conj {G : Type u} {Y : Type v} [Group G] [TopologicalSpace G]
    {B : TwistedSpace G Y} (U : TwistedUnit B) {κ : G} (hκ : κ ∈ U.K) (p : Y) :
    U.test B (B.conj κ p) = U.test B p := by
  by_cases hp : p ∈ (fun k => B.left k U.origin) '' (U.K : Set G)
  · rw [TwistedUnit.test, Set.indicator_of_mem hp, Set.indicator_of_mem ((U.conj_mem_iff hκ p).2 hp)]
  · rw [TwistedUnit.test, Set.indicator_of_notMem hp,
      Set.indicator_of_notMem (fun h => hp ((U.conj_mem_iff hκ p).1 h))]

/-- The integral in §4.4 (2) restricts to (3) with coefficient one. -/
theorem unitRestriction : UnitRestrictionStatement.{u, v, w, l} := by
  intro G _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ Y B U δ j hj L _ X k S hδ hS _ _ _ _ _ _ _ _
    dg ds _ ν hU hT dd _ dt _ _ ν' hν' hKD hmap ω hω v hv hωK hvK hsupp hval hmeas hint
  have := hU.ambient
  have := hU.centralizer
  -- the restricted integrand on `D`
  have hΨT : ∀ t : stabilizer D X, ∀ d : D,
      (fun d : D => k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X) * ((ω (j d) : ℂ) * v (j d)))
          (t.val * d) =
        (fun d : D => k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X) * ((ω (j d) : ℂ) * v (j d))) d := by
    intro t d
    have hq : (Quotient.mk _ (t.val * d) : LeftQuotient (stabilizer D X)) = Quotient.mk _ d := by
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have e : d * (t.val * d)⁻¹ = t.val⁻¹ := by group
      rw [e]
      exact (stabilizer D X).inv_mem t.property
    have h1 := congrArg (ActionOrbital.orbitFunction D X (k.indicator fun _ => (1 : ℂ))) hq
    have h2 := congrArg (restrictedWeight j hS ω hω v hv) hq
    simp only [ActionOrbital.orbitFunction, restrictedWeight, descend_mk] at h1 h2
    simp only [h1, h2]
  have hΦS : ∀ s : S, ∀ g : G,
      U.test B (B.conj (s.val * g) δ) * (ω (s.val * g) : ℂ) * v (s.val * g) =
        U.test B (B.conj g δ) * (ω g : ℂ) * v g := by
    intro s g
    have hc : B.conj s.val δ = δ := hδ s.property
    rw [B.conj_mul, hc, map_mul, hω s, one_mul, hv]
  have hsupp' : ∀ g : G, U.test B (B.conj g δ) * (ω g : ℂ) * v g ≠ 0 →
      ∃ d : D, ∃ κ ∈ U.K, g = j d * κ := by
    intro g hg
    refine hsupp g fun h0 => hg ?_
    rw [h0, zero_mul, zero_mul]
  have hΨ : ∀ d : D, k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X) * ((ω (j d) : ℂ) * v (j d)) =
      ∫ κ in (U.K : Set G),
        U.test B (B.conj (j d * κ) δ) * (ω (j d * κ) : ℂ) * v (j d * κ) ∂dg := by
    intro d
    have hK : MeasurableSet (U.K : Set G) := U.isOpen.measurableSet
    rw [setIntegral_congr_fun hK (g := fun _ =>
      k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X) * ((ω (j d) : ℂ) * v (j d))) ?_]
    · rw [setIntegral_const, measureReal_def, hU.mass, ENNReal.toReal_one, one_smul]
    · intro κ hκ
      simp only
      rw [B.conj_mul, U.test_conj hκ, hval d, map_mul, Units.val_mul, hωK κ hκ, Units.val_one,
        mul_one, hvK _ κ hκ, mul_assoc]
  have key := hU.compatible.integral_descend_eq_of_compactOpen j hj U.K U.isOpen U.isCompact
    hT hS hmap hν' (fun g => U.test B (B.conj g δ) * (ω g : ℂ) * v g) hmeas hΦS hsupp' hint
    (fun d => k.indicator (fun _ => (1 : ℂ)) (d⁻¹ • X) * ((ω (j d) : ℂ) * v (j d))) hΨ hΨT
  change ∫ q, descend S (fun g => U.test B (B.conj g δ) * (ω g : ℂ) * v g) hΦS q ∂ν = _
  rw [key, hKD, ENNReal.toReal_one, inv_one, one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h d => rfl

end Langlands.Endoscopy.Weighted
