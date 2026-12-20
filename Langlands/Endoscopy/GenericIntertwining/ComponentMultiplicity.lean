import Langlands.Endoscopy.GenericIntertwining.ComponentCoefficient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # One connected Jacquet family suffices -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory Whittaker

universe g v u

variable {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    {H : Subgroup G} {ε : G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type u} [AddCommGroup W] [Module ℂ W] {π : ℂ → Representation ℂ D.M V}

namespace Component

/-- Multiplicity one on the connected Levi supplies both coordinates of every
full inducing functional, including when one of the two coordinates vanishes. -/
theorem Reflection.multiples (r : Reflection H ε) (hN : D.N ≤ H) (he : ε ∈ D.M)
    {τ : ℂ → Representation ℂ (H.subgroupOf D.M) W}
    {i : ∀ z, (τ z).IntertwiningMap ((π z).comp (H.subgroupOf D.M).subtype)}
    (hi : ∀ z, Tempered.ConjugatePieces (H.subgroupOf D.M) ⟨ε,he⟩ (π z) (τ z) (i z))
    (hπ : ∀ z, π z ⟨ε,he⟩ = π 0 ⟨ε,he⟩) (hf : ∀ z, (i z).toLinearMap = (i 0).toLinearMap)
    {U₀ : Subgroup D.M} {χ₀ : U₀ →* ℂˣ} (h₀ : U₀ ≤ H.subgroupOf D.M)
    (hχ : Outer.Preserves ⟨ε,he⟩ U₀ χ₀) (h1 : Module.finrank ℂ (componentSpace h₀ χ₀ (τ 0)) = 1)
    {ℓ : componentSpace h₀ χ₀ (τ 0)} (hℓ : ℓ ≠ 0) (ω : functionals U₀ χ₀ (π 0)) :
    ∃ a b : ℂ, Nonempty (Coordinates hN he π (fun z => (τ z).comp (leviSwap hN).toMonoidHom)
      ω.val (a • ℓ.val) (b • ℓ.val)) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one h1 hℓ (pair h₀ hχ (i 0) ω).1
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one h1 hℓ (pair h₀ hχ (i 0) ω).2
  refine ⟨a,b,?_⟩
  change Nonempty (Coordinates _ _ _ _ _ (a • ℓ).val (b • ℓ).val)
  rw [ha,hb]
  exact ⟨r.coordinates hN he hi hπ hf ω.val⟩

end Component

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {U K : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U} {ω : Module.Dual ℂ V}
    {Ω : ∀ z, functionals U χ (D.ind (π z))} {S A : Set ℂ}

omit [BorelSpace G] in
/-- Scaling the inducing functional scales its continued Jacquet integral. -/
theorem JacquetCell.Continues.smul (h : c.Continues χ D K π ω Ω S A) (a : ℂ) :
    c.Continues χ D K π (a • ω) (fun z => a • Ω z) S A where
  compact := h.compact
  isOpen := h.isOpen
  iwasawa := h.iwasawa
  lifts := h.lifts
  zero := h.zero
  connected := h.connected
  openSet := h.openSet
  region := h.region
  openRegion := h.openRegion
  nonempty := h.nonempty
  integral z hz f := by
    have he : c.integrand χ D (π z) (a • ω) f = fun n => a * c.integrand χ D (π z) ω f n := by
      funext n
      simp only [JacquetCell.integrand, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    obtain ⟨hi,hi'⟩ := h.integral z hz f
    unfold JacquetCell.HasIntegral
    rw [he, integral_const_mul, hi']
    exact ⟨hi.const_mul a,rfl⟩
  analytic f hf := analyticOnNhd_const.mul (h.analytic f hf)

namespace Component

variable [LocallyCompactSpace H] {hN : D.N ≤ H} {he : ε ∈ D.M} {hU : U ≤ H}
    {hl : c.long ∈ H} {σ : ℂ → Representation ℂ (part hN).M W}
    {ℓ : Module.Dual ℂ W}
    {Ω' : ∀ z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ z))}

/-- The two Jacquet continuations compared by restriction to a connected constituent. -/
structure JacquetRestriction (hU : U ≤ H) (hN : D.N ≤ H) (K : Subgroup G) (χ : U →* ℂˣ)
    (c : JacquetCell U) (hl : c.long ∈ H) (π : ℂ → Representation ℂ D.M V)
    (σ : ℂ → Representation ℂ (part hN).M W) (ω : Module.Dual ℂ V) (ℓ : Module.Dual ℂ W)
    (Ω : ∀ z, functionals U χ (D.ind (π z)))
    (Ω' : ∀ z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ z)))
    (S A : Set ℂ) : Prop where
  full : c.Continues χ D K π ω Ω S A
  constituent : (partCell hU c hl).Continues (partChar hU χ) (part hN)
    (K.subgroupOf H) σ ℓ Ω' S A

theorem JacquetRestriction.pair (h : JacquetRestriction hU hN K χ c hl π σ ω ℓ Ω Ω' S A)
    (a b : ℂ) : JacquetPair hU hN K χ c hl π σ ω (a • ℓ) (b • ℓ) Ω
      (fun z => a • Ω' z) (fun z => b • Ω' z) S A :=
  ⟨h.full, h.constituent.smul a, h.constituent.smul b⟩

variable (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H) (ho : IsOpen (H : Set G))
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hR w hw).domain] [BorelSpace (partLift hN hR w hw).domain]
    {μ : Measure w.domain} {ν : Measure (partLift hN hR w hw).domain}
    {J : (D.ind (π 0)).IntertwiningMap (E.ind (w.act (π 0)))}
    {J' : ((part hN).ind (σ 0)).IntertwiningMap
      ((part hR).ind ((partLift hN hR w hw).act (σ 0)))}
    {d : JacquetCell U} {hl' : d.long ∈ H} {K' : Subgroup G} {S' A' : Set ℂ}
    {Λ : ∀ z, functionals U χ (E.ind (w.act (π z)))}
    {Λ' : ∀ z, functionals (U.subgroupOf H) (partChar hU χ)
      ((part hR).ind ((partLift hN hR w hw).act (σ z)))}

/-- A functional pulled back along one projection needs no reflection symmetry. -/
theorem JacquetRestriction.smul_eval (T : ∀ z, (leviPart hN (π z)).IntertwiningMap (σ z))
    (hT : ∀ z, (T z).toLinearMap = (T 0).toLinearMap)
    {a : ℂ} (ha : ω = (a • ℓ).comp (T 0).toLinearMap)
    (h : JacquetRestriction hU hN K χ c hl π σ ω ℓ Ω Ω' S A) (f₀ : D.sections (π 0)) :
    (Ω 0).val f₀ = a * (Ω' 0).val (project hN ho (T 0) f₀) := by
  obtain ⟨f,hf,rfl⟩ := h.full.lifts f₀
  have g := h.constituent.smul a
  apply h.full.eval_zero hf (g.analytic _ (project_flat hN ho T hT hf))
  intro z hz
  have e : ω = (a • ℓ).comp (T z).toLinearMap := by rw [hT, ha]
  rw [e]
  exact (project_integral hU c hl χ hN ho (T z) _ _ _).mp (g.integral z hz _)

include ho in
/-- Transfer for one coordinate. This includes the identity projection on
the restriction of the Levi representation, even if the Levi lies in `H`. -/
theorem JacquetRestriction.coefficient (T : ∀ z, (leviPart hN (π z)).IntertwiningMap (σ z))
    (hT : ∀ z, (T z).toLinearMap = (T 0).toLinearMap)
    {a : ℂ} (ha : ω = (a • ℓ).comp (T 0).toLinearMap)
    (h : JacquetRestriction hU hN K χ c hl π σ ω ℓ Ω Ω' S A)
    (h' : JacquetRestriction hU hR K' χ d hl' (fun z => w.act (π z))
      (fun z => (partLift hN hR w hw).act (σ z)) ω ℓ Λ Λ' S' A')
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G)) (hs : IsSmooth (σ 0))
    (hJ : w.Realizes (π 0) μ J) (hJ' : (partLift hN hR w hw).Realizes (σ 0) ν J')
    {C : ℂ} (e : ∀ f, C * (Λ' 0).val (J' f) = (Ω' 0).val f) (f : D.sections (π 0)) :
    C * (Λ 0).val (J f) = (Ω 0).val f := by
  rw [h.smul_eval ho T hT ha, h'.smul_eval ho (fun z => moved hN hR w hw (T z)) hT ha]
  rw [project_weyl hN hR w hw ho hm hM hJ (T 0) hs hJ', mul_left_comm, e]

include ho in
/-- The full coefficient follows from the coefficient on one connected
functional, with coordinates supplied by `Reflection.multiples`. -/
theorem JacquetRestriction.coefficient_of_multiples
    [LocallyCompactSpace c.domain] [Measure.Regular c.μ]
    [LocallyCompactSpace d.domain] [Measure.Regular d.μ]
    (hx : ∃ a b : ℂ, Nonempty (Coordinates hN he π σ ω (a • ℓ) (b • ℓ)))
    (he' : ε ∈ E.M) (hc : Commute ε w.rep)
    (s : CellSymmetry c χ ε) (t : CellSymmetry d χ ε) (hK : ε ∈ K) (hK' : ε ∈ K')
    (h : JacquetRestriction hU hN K χ c hl π σ ω ℓ Ω Ω' S A)
    (h' : JacquetRestriction hU hR K' χ d hl' (fun z => w.act (π z))
      (fun z => (partLift hN hR w hw).act (σ z)) ω ℓ Λ Λ' S' A')
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G)) (hs : IsSmooth (σ 0))
    (hJ : w.Realizes (π 0) μ J) (hJ' : (partLift hN hR w hw).Realizes (σ 0) ν J')
    {C : ℂ} (e : ∀ f, C * (Λ' 0).val (J' f) = (Ω' 0).val f) (f : D.sections (π 0)) :
    C * (Λ 0).val (J f) = (Ω 0).val f := by
  obtain ⟨a,b,⟨X⟩⟩ := hx
  have scaled (x : ℂ) (g : (part hN).sections (σ 0)) :
      C * (x • Λ' 0).val (J' g) = (x • Ω' 0).val g := by
    change C * (x * (Λ' 0).val (J' g)) = x * (Ω' 0).val g
    rw [mul_left_comm, e]
  exact JacquetPair.coefficient hR w hw ho X he' hc s t hK hK' (h.pair a b)
    (h'.pair a b) hm hM hs hJ hJ' (scaled a) (scaled b) f

end Component
end Langlands.Endoscopy.GenericIntertwining
