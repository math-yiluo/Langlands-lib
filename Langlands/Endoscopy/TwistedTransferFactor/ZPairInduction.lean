import Langlands.Endoscopy.TwistedTransferFactor.ZPairLift

/-! An explicit auxiliary torus for the lifting argument of KS §2.2. -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology
universe u v w a b

namespace InducedCentre

variable {W : Type u} {Γ : Type a} [Group W] [Group Γ] (σ : W →* Γ) (C : Type b) [CommGroup C]

/-- Coinduction from the kernel of `σ` in right translation coordinates. -/
@[instance_reducible] def translation : MulDistribMulAction W (Γ → C) where
  smul t f a := f (a * σ t)
  one_smul f := by change (fun a ↦ f (a * σ 1)) = f; simp
  mul_smul t w f := by
    change (fun a ↦ f (a * σ (t * w))) = (fun a ↦ f (a * σ t * σ w))
    simp only [map_mul, mul_assoc]
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Functions normalized at the identity provide coordinates on the quotient. -/
def normalized (Γ : Type a) [Group Γ] : Subgroup (Γ → C) :=
  (Pi.evalMonoidHom (fun _ : Γ ↦ C) 1).ker

variable [MulDistribMulAction Γ C]

/-- Divide by the orbit of the value at the identity. -/
def project (Γ : Type a) [Group Γ] [MulDistribMulAction Γ C] : (Γ → C) →* normalized C Γ where
  toFun f := ⟨fun a ↦ f a / (a • f 1), show f 1 / ((1 : Γ) • f 1) = 1 by simp⟩
  map_one' := by
    apply Subtype.ext
    funext a
    change (1 : C) / (a • (1 : C)) = 1
    simp
  map_mul' f g := by
    apply Subtype.ext
    funext a
    change f a * g a / (a • (f 1 * g 1)) = f a / (a • f 1) * (g a / (a • g 1))
    rw [smul_mul', mul_div_mul_comm]

/-- Transport right translation to the normalized representatives. -/
@[instance_reducible] def quotientAction : MulDistribMulAction W (normalized C Γ) := by
  letI := translation σ C
  letI : SMul W (normalized C Γ) := ⟨fun t f ↦ project C Γ (t • f.val)⟩
  refine Function.Surjective.mulDistribMulAction (project C Γ) ?_ ?_
  · intro f
    refine ⟨f.val, Subtype.ext ?_⟩
    funext a
    change f.val a / (a • f.val 1) = f.val a
    rw [show f.val 1 = 1 from f.property, smul_one, div_one]
  · intro t f
    apply Subtype.ext
    funext a
    change f (a * σ t) / (a • f (1 * σ t)) =
      f (a * σ t) / ((a * σ t) • f 1) / (a • (f (1 * σ t) / ((1 * σ t) • f 1)))
    rw [one_mul, smul_div', mul_smul, div_div_div_cancel_right]

/-- The single first cohomology surjectivity needed for the coinduced presentation. -/
def HasLift [TopologicalSpace W] [TopologicalSpace C] : Prop :=
  letI := translation σ C
  letI := quotientAction σ C
  SurjectiveOnH1 W (project C Γ)

end InducedCentre

/-- Reduce the auxiliary cocycle of the lifting argument to a homomorphism on the
subgroup over a finite splitting field. -/
def ZPairInductionStatement : Prop :=
  ∀ {W : Type u} {E : Type v} {B : Type w} [Group W] [Group E] [Group B]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B]
    (p : E →* W) (q : B →* W), Continuous p → Continuous q →
    ∀ (i : p.ker →* B), IsClosedEmbedding i → (∀ h, q (i h) = 1) →
    ∀ (c : W →* E), Continuous c → (∀ t, p (c t) = t) →
    ∀ (P : Subgroup E), IsQuotientMap (fun z : P ↦ p z) →
    ∀ (s : W →* B), Continuous s → (∀ t, q (s t) = t) →
      (∀ (z : P) (h k : p.ker), z.val * h.val = k.val * z.val →
        s (p z) * i h = i k * s (p z)) →
    ∀ {Γ : Type a} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
      (σ : W →* Γ), Continuous σ → Function.Surjective σ →
    ∀ {C : Type b} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
      [MulDistribMulAction Γ C] [ContinuousSMul Γ C], InducedCentre.HasLift σ C →
    ∀ (j : C →* B), Continuous j → Function.Injective j → (∀ v, q (j v) = 1) →
      (∀ v h, Commute (j v) (i h)) →
      (∀ (t : W) v, s t * j v = j (σ t • v) * s t) →
    ∀ (ρ : (σ.comp (p.comp P.subtype)).ker →* C), Continuous ρ →
      (∀ (z : (σ.comp (p.comp P.subtype)).ker) (hz : p z.val.val = 1), j (ρ z) = i ⟨z.val.val, hz⟩) →
      ∃ ξ : E →* B, IsZPairMap p q i ξ ∧ IsClosedEmbedding ξ

end Langlands.Endoscopy.TwistedTransferFactor
