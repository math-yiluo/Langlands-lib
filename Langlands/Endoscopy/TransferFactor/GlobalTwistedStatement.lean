import Langlands.Endoscopy.TransferFactor.GlobalTwisted

/-! # Twisted product formula for the corrected transfer factors -/

noncomputable section
open Langlands.Global
namespace Langlands.Endoscopy.TransferFactor.Global.Twisted
open TwistedTransferFactor

universe u w

/-- KS Lemma 7.3.A and Corollary 7.3.B on the matching locus, including the
normalization of the local absolute factors. Both sign conventions use the
pairing of (C.2.2) to specify the obstruction value. -/
def ProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type} [Group W] {X : Type u}
    (L : Family.{u,w} F X) (a b : Reference L W) (r : Relative L a b),
    a.splitLift.loc.Compatible → b.splitLift.loc.Compatible → r.lift.loc.Compatible →
    HasFiniteProduct (fun v => (L.values v).I a.x) 1 ∧
    HasFiniteProduct (fun v => (L.values v).II a.x) 1 ∧
    HasFiniteProduct (fun v => (L.values v).IV a.x) 1 ∧
    HasFiniteProduct (fun v => (L.values v).III a.x b.x) (a.obs.value / b.obs.value) ∧
    (∀ v x y, L.ratio .prime x y v * L.ratio .renormalized x y v =
      ((L.values v).IV x / (L.values v).IV y) ^ 2) ∧
    ∀ n : Convention,
      HasFiniteProduct (L.ratio n a.x b.x) (a.weight L n / b.weight L n) ∧
      deltaA L n b a.x = a.weight L n ∧
      ∀ Δ, L.Absolute n Δ →
        (∀ x, (L.ratio n x a.x).HasFiniteMulSupport →
          (L.ratio n x b.x).HasFiniteMulSupport ∧ deltaA L n a x = deltaA L n b x) ∧
        (∀ v₀ : Places F, ∃ Φ, L.Absolute n Φ ∧ (∀ v, v ≠ v₀ → Φ v b.x = 1) ∧
          HasFiniteProduct (fun v => Φ v b.x) (b.weight L n)) ∧
        (HasFiniteProduct (fun v => Δ v b.x) (b.weight L n) →
          HasFiniteProduct (fun v => Δ v a.x) (a.weight L n) ∧
          ∀ x, (L.ratio n x b.x).HasFiniteMulSupport →
            HasFiniteProduct (fun v => Δ v x) (deltaA L n b x))

end Langlands.Endoscopy.TransferFactor.Global.Twisted
