import Langlands.Endoscopy.GenericIntertwining.ComponentProjection
import Langlands.Endoscopy.GenericIntertwining.ComponentReflection

/-! # A common local coefficient from one connected constituent -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open MeasureTheory Whittaker

universe g v u

variable {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    {H : Subgroup G} {ε : G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    {hN : D.N ≤ H} {he : ε ∈ D.M} {π : ℂ → Representation ℂ D.M V}
    {σ : ℂ → Representation ℂ (part hN).M W}
    {ω : Module.Dual ℂ V} {ω₁ ω₂ : Module.Dual ℂ W}

/-- A projection constant along a parameter line and coordinates of the inducing functional. -/
structure Coordinates (hN : D.N ≤ H) (he : ε ∈ D.M) (π : ℂ → Representation ℂ D.M V)
    (σ : ℂ → Representation ℂ (part hN).M W)
    (ω : Module.Dual ℂ V) (ω₁ ω₂ : Module.Dual ℂ W) where
  proj : ∀ z, (leviPart hN (π z)).IntertwiningMap (σ z)
  fixed : ∀ z, (proj z).toLinearMap = (proj 0).toLinearMap
  expand : ∀ z, ω = ω₁.comp (proj z).toLinearMap +
    (ω₂.comp (proj z).toLinearMap).comp (π z ⟨ε,he⟩)

/-- A splitting into conjugate pieces along the line gives the coordinates.
Only the action of the reflection and the inclusions have to stay fixed. -/
def Reflection.coordinates (r : Reflection H ε) (hN : D.N ≤ H) (he : ε ∈ D.M)
    {τ : ℂ → Representation ℂ (H.subgroupOf D.M) W}
    {i : ∀ z, (τ z).IntertwiningMap ((π z).comp (H.subgroupOf D.M).subtype)}
    (hi : ∀ z, Tempered.ConjugatePieces (H.subgroupOf D.M) ⟨ε,he⟩ (π z) (τ z) (i z))
    (hπ : ∀ z, π z ⟨ε,he⟩ = π 0 ⟨ε,he⟩) (hf : ∀ z, (i z).toLinearMap = (i 0).toLinearMap)
    (ω : Module.Dual ℂ V) :
    Coordinates hN he π (fun z => (τ z).comp (leviSwap hN).toMonoidHom) ω
      (ω.comp (i 0).toLinearMap) (ω.comp (π 0 ⟨ε,he⟩ ∘ₗ (i 0).toLinearMap)) where
  proj z := r.leviProjection hN he (hi z)
  fixed z := first_eq (hi z) (hi 0) (hπ z) (hf z)
  expand z := by
    have e := (r.inside he).expand (hi z) ω
    rw [hf z, hπ z] at e
    rw [hπ z]
    exact e

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
    (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H)

omit [LocallyCompactSpace G] in
/-- The target reflection acts on the same carrier by the same operator. -/
theorem act_reflection (he : ε ∈ D.M) (he' : ε ∈ E.M) (hc : Commute ε w.rep)
    (ρ : Representation ℂ D.M V) : w.act ρ ⟨ε,he'⟩ = ρ ⟨ε,he⟩ := by
  have eq : w.levi ⟨ε,he⟩ = ⟨ε,he'⟩ := by
    apply Subtype.ext
    change w.rep * ε * w.rep⁻¹ = ε
    rw [← hc.eq, mul_inv_cancel_right]
  rw [← eq]
  exact congrArg ρ (w.levi.symm_apply_apply _)

/-- Transport the coordinates across a commuting Weyl representative. -/
def Coordinates.transport (he' : ε ∈ E.M) (hc : Commute ε w.rep)
    (X : Coordinates hN he π σ ω ω₁ ω₂) :
    Coordinates hR he' (fun z => w.act (π z)) (fun z => (partLift hN hR w hw).act (σ z))
      ω ω₁ ω₂ where
  proj z := moved hN hR w hw (X.proj z)
  fixed z := X.fixed z
  expand z := by
    rw [act_reflection w he he' hc]
    exact X.expand z

variable [MeasurableSpace G] [BorelSpace G] {U K : Subgroup G} {χ : U →* ℂˣ} {hU : U ≤ H}
    {c : JacquetCell U} {hl : c.long ∈ H}

/-- Jacquet continuations on the full group and on one connected constituent
with two choices of inducing functional. The domains are local to this triple. -/
structure JacquetPair (hU : U ≤ H) (hN : D.N ≤ H) (K : Subgroup G) (χ : U →* ℂˣ)
    (c : JacquetCell U) (hl : c.long ∈ H) (π : ℂ → Representation ℂ D.M V)
    (σ : ℂ → Representation ℂ (part hN).M W) (ω : Module.Dual ℂ V)
    (ω₁ ω₂ : Module.Dual ℂ W) (Ω : ∀ z, functionals U χ (D.ind (π z)))
    (Ω₁ Ω₂ : ∀ z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ z)))
    (S A : Set ℂ) : Prop where
  full : c.Continues χ D K π ω Ω S A
  first : (partCell hU c hl).Continues (partChar hU χ) (part hN)
    (K.subgroupOf H) σ ω₁ Ω₁ S A
  second : (partCell hU c hl).Continues (partChar hU χ) (part hN)
    (K.subgroupOf H) σ ω₂ Ω₂ S A

variable (ho : IsOpen (H : Set G)) [LocallyCompactSpace c.domain] [Measure.Regular c.μ]
    {Ω : ∀ z, functionals U χ (D.ind (π z))}
    {Ω₁ Ω₂ : ∀ z, functionals (U.subgroupOf H) (partChar hU χ) ((part hN).ind (σ z))}
    {S A : Set ℂ}

/-- Evaluation splits after analytic continuation of each term. -/
theorem JacquetPair.eval (X : Coordinates hN he π σ ω ω₁ ω₂)
    (s : CellSymmetry c χ ε) (hK : ε ∈ K)
    (h : JacquetPair hU hN K χ c hl π σ ω ω₁ ω₂ Ω Ω₁ Ω₂ S A) (f : D.sections (π 0)) :
    (Ω 0).val f = (Ω₁ 0).val (project hN ho (X.proj 0) f) +
      (Ω₂ 0).val (project hN ho (X.proj 0) (D.ind (π 0) ε f)) :=
  s.expand_zero he hU hN ho hK X.proj X.fixed X.expand h.full h.first h.second f

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hR w hw).domain] [BorelSpace (partLift hN hR w hw).domain]
    {μ : Measure w.domain} {ν : Measure (partLift hN hR w hw).domain}
    {J : (D.ind (π 0)).IntertwiningMap (E.ind (w.act (π 0)))}
    {J' : ((part hN).ind (σ 0)).IntertwiningMap
      ((part hR).ind ((partLift hN hR w hw).act (σ 0)))}
    {d : JacquetCell U} [LocallyCompactSpace d.domain] [Measure.Regular d.μ]
    {hl' : d.long ∈ H} {K' : Subgroup G} {S' A' : Set ℂ}
    {Λ : ∀ z, functionals U χ (E.ind (w.act (π z)))}
    {Λ₁ Λ₂ : ∀ z, functionals (U.subgroupOf H) (partChar hU χ)
      ((part hR).ind ((partLift hN hR w hw).act (σ z)))}

include ho in
/-- Transfer a connected coefficient for the two inducing functionals on one
constituent to the full representation. Only the Weyl operators at the centre
of the lines have to be given by integrals. -/
theorem JacquetPair.coefficient (X : Coordinates hN he π σ ω ω₁ ω₂)
    (he' : ε ∈ E.M) (hc : Commute ε w.rep)
    (s : CellSymmetry c χ ε) (t : CellSymmetry d χ ε) (hK : ε ∈ K) (hK' : ε ∈ K')
    (h : JacquetPair hU hN K χ c hl π σ ω ω₁ ω₂ Ω Ω₁ Ω₂ S A)
    (h' : JacquetPair hU hR K' χ d hl' (fun z => w.act (π z))
      (fun z => (partLift hN hR w hw).act (σ z)) ω ω₁ ω₂ Λ Λ₁ Λ₂ S' A')
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G)) (hs : IsSmooth (σ 0))
    (hJ : w.Realizes (π 0) μ J) (hJ' : (partLift hN hR w hw).Realizes (σ 0) ν J')
    {C : ℂ} (e₁ : ∀ f, C * (Λ₁ 0).val (J' f) = (Ω₁ 0).val f)
    (e₂ : ∀ f, C * (Λ₂ 0).val (J' f) = (Ω₂ 0).val f) (f : D.sections (π 0)) :
    C * (Λ 0).val (J f) = (Ω 0).val f := by
  have hp := project_weyl hN hR w hw ho hm hM hJ (X.proj 0) hs hJ'
  rw [h.eval ho X s hK, h'.eval ho (X.transport hR w hw he' hc) t hK']
  dsimp only [Coordinates.transport]
  rw [← J.isIntertwining _ _ ε f, hp, hp, mul_add, e₁, e₂]

end Langlands.Endoscopy.GenericIntertwining.Component
