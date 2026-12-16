import Langlands.Ngo.LinearSpringer.BLattice

/-! # The unit dévissage of the linear local Picard group -/

universe u v

namespace Langlands.Ngo.LinearSpringer

/-- Ngô §3.6.2 at the level of groups: for `P` monic, the units of `B` lie in the units of the
normalization `B♭`, and any homomorphism from `Eˣ` onto a commutative group with kernel the
units of `B♭` descends to `Eˣ/Bˣ`, onto the same group, with kernel `(B♭)ˣ/Bˣ`. This is the
exact sequence `1 → (B♭)ˣ/Bˣ → Eˣ/Bˣ → Eˣ/(B♭)ˣ → 1` composed with an identification of the
last group. -/
def UnitDevissageStatement : Prop :=
  ∀ (K : Type u) [Field K] (P : Polynomial (PowerSeries K)), P.Monic →
    orderUnits P ≤ normalizationUnits P ∧
    ∀ (A : Type v) [CommGroup A] (v : (E P)ˣ →* A),
      Function.Surjective v → v.ker = normalizationUnits P →
      ∃ w : (E P)ˣ ⧸ orderUnits P →* A,
        (∀ e : (E P)ˣ, w (QuotientGroup.mk e) = v e) ∧ Function.Surjective w ∧
        w.ker = (normalizationUnits P).map (QuotientGroup.mk' (orderUnits P))

end Langlands.Ngo.LinearSpringer
