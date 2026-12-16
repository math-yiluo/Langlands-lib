import Langlands.Endoscopy.StableOrbit

/-! # Descent data in a geometric orbit

A cocycle twists the fixed point condition. Changing the trivialization changes
both the cocycle and the representative in the orbit.
-/

namespace Langlands.Endoscopy.StableOrbit

open TwistedConjugacy

universe u v w

variable {Γ : Type u} (G : Type v) {X : Type w} [Group Γ] [TopologicalSpace Γ]
  [Group G] [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
  (x : MulAction.fixedPoints Γ X)

/-- A locally constant cocycle together with a point of the orbit fixed for its twist. -/
structure DescentPair where
  cocycle : Cocycle Γ G
  locallyConstant : IsLocallyConstant cocycle.val
  point : X
  mem : point ∈ MulAction.orbit G x.val
  fixed : ∀ σ : Γ, cocycle.val σ • (σ • point) = point

/-- Simultaneous change of trivialization of the cocycle and of the point. -/
def descentSetoid : Setoid (DescentPair G x) where
  r p q := ∃ b : G, q.point = b⁻¹ • p.point ∧
    ∀ σ : Γ, q.cocycle.val σ = b⁻¹ * p.cocycle.val σ * (σ • b)
  iseqv := by
    constructor
    · exact fun p => ⟨1, by simp, fun σ => by simp⟩
    · rintro p q ⟨b, hp, hc⟩
      refine ⟨b⁻¹, by rw [inv_inv, hp, smul_inv_smul], fun σ => ?_⟩
      rw [hc, inv_inv, smul_inv']
      group
    · rintro p q r ⟨b, hp, hc⟩ ⟨d, hq, he⟩
      refine ⟨b * d, by rw [hq, hp, mul_inv_rev, mul_smul], fun σ => ?_⟩
      rw [he, hc, smul_mul']
      group

abbrev DescentClasses := Quotient (descentSetoid G x)

/-- Forgetting the point gives the class of the underlying cocycle. -/
def forgetPoint : DescentClasses G x → LocallyConstantH1 Γ G :=
  Quotient.lift (fun p => ⟨Quotient.mk _ p.cocycle, p.cocycle, p.locallyConstant, rfl⟩) (by
    rintro p q ⟨b, _, hb⟩
    exact Subtype.ext (Quotient.sound ⟨b, hb⟩))

/-- Rational endpoints, with the trivial cocycle. -/
def trivialPair (g : Transporter G x) : DescentPair G x where
  cocycle := ⟨fun _ => 1, by simp⟩
  locallyConstant := IsLocallyConstant.const 1
  point := g.val • x.val
  mem := ⟨g.val, rfl⟩
  fixed σ := (one_smul G _).trans (g.property σ)

/-- All stabilizer classes occur for twisted points. The invariant has the indicated
representative for every choice of transporter and agrees with the untwisted formula. -/
def DescentStatement : Prop :=
  ∀ (Γ : Type u) (G : Type v) (X : Type w) [Group Γ] [TopologicalSpace Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X] [SMulDistribClass Γ G X]
    (x : MulAction.fixedPoints Γ X),
    (∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g)) →
    ∃ e : DescentClasses G x ≃ LocallyConstantH1 Γ (isotropy G x),
      (∀ c, includeH1 G x (e c).val = (forgetPoint G x c).val) ∧
      (∀ (p : DescentPair G x) (g : G), g • x.val = p.point →
        ∃ z : Cocycle Γ (isotropy G x), IsLocallyConstant z.val ∧
          (∀ σ : Γ, (z.val σ).val = g⁻¹ * p.cocycle.val σ * (σ • g)) ∧
          (e (Quotient.mk _ p)).val = Quotient.mk _ z) ∧
      ∀ g : Transporter G x, (e (Quotient.mk _ (trivialPair G x g))).val =
        Quotient.mk _ (transporterCocycle G x g)

end Langlands.Endoscopy.StableOrbit
