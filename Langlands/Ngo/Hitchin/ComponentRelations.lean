import Langlands.Ngo.Local.CoinvariantDual
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cocharacter relations on inertia and monodromy strata

Ngô §§4.10.3 and 5.5.2–4. Describe the relations on the cocharacter
lattice by annihilators in the dual torus.
-/

noncomputable section

open Representation

universe u v w z

namespace Langlands.Ngo.Hitchin

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
  (ρ : Representation ℤ G M) {K : Type w} [Field K]
  (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)

/-- Relations for the Picard stack of the neutral centralizer model. -/
def neutralRelations (P : Subgroup G × Subgroup G) : AddSubgroup M :=
  (Coinvariants.mk (ρ.comp P.2.subtype)).toAddMonoidHom.ker

/-- Points of the dual torus fixed by monodromy, with inertia contained
in the specified subgroup at the point. In the cameral application `W₀ κ`
is the Weyl group of the connected centralizer of `κ` in the dual group. -/
def componentDualPoints (P : Subgroup G × Subgroup G) :
    Set (Multiplicative M →* Kˣ) :=
  {κ | κ ∈ Local.fixedDualPoints (ρ.comp P.2.subtype) K ∧ P.1 ≤ W₀ κ}

/-- The simultaneous kernel of the specified points of the dual torus. -/
def cocharacterAnnihilator (S : Set (Multiplicative M →* Kˣ)) : AddSubgroup M :=
  ⨅ κ ∈ S, (MonoidHom.toAdditiveRight κ).ker

/-- Relations for the Picard stack of the full centralizer model. -/
def componentRelations (P : Subgroup G × Subgroup G) : AddSubgroup M :=
  cocharacterAnnihilator (componentDualPoints ρ W₀ P)

/-- A dual image determines the kernel of the cocharacter map. Larger
subgroup pairs impose more relations and the full centralizer quotient
receives the neutral model quotient. -/
def ComponentRelationsStatement : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (K : Type w) [Field K] [IsAlgClosed K] [CharZero K],
    (∀ (C : Type z) [AddCommGroup C] (q : M →+ C),
      cocharacterAnnihilator
        {κ : Multiplicative M →* Kˣ |
          ∃ χ : Multiplicative C →* Kˣ, χ.comp q.toMultiplicative = κ} = q.ker) ∧
    ∀ (G : Type u) [Group G] (ρ : Representation ℤ G M)
      (W₀ : (Multiplicative M →* Kˣ) → Subgroup G),
      Antitone (fun P : Subgroup G × Subgroup G =>
        (Local.fixedDualPoints (ρ.comp P.2.subtype) K : Set (Multiplicative M →* Kˣ))) ∧
      Antitone (componentDualPoints ρ W₀) ∧
      Monotone (neutralRelations ρ) ∧ Monotone (componentRelations ρ W₀) ∧
      ∀ P : Subgroup G × Subgroup G,
        neutralRelations ρ P =
          cocharacterAnnihilator
            (Local.fixedDualPoints (ρ.comp P.2.subtype) K : Set (Multiplicative M →* Kˣ)) ∧
        neutralRelations ρ P ≤ componentRelations ρ W₀ P

end Langlands.Ngo.Hitchin
