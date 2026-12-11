import Langlands.BaseChange.Unitary.SimilitudeIwahori
import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace

/-!
# Jacquet's lemma for the standard Iwahori subgroup of a similitude model

The statement that a nonzero vector of a Jacquet module of an admissible representation of
the similitude group, fixed by a Levi conjugate of the standard Iwahori subgroup of the
Levi, comes from a nonzero vector fixed by the standard Iwahori subgroup.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v w x

/-- **Jacquet's lemma for the standard Iwahori subgroup** of a similitude model. Let `p` be a
positive elementary parameter whose scalar `π` has valuation less than one in every
coefficient field, and let `ρ` be an admissible complex representation of the similitude
group. If the unnormalized Jacquet module of `ρ` along the radical of the shape of `p` has
a nonzero vector fixed by a subgroup `K` of the standard Levi containing a Levi conjugate
of the standard Iwahori subgroup of the Levi, then `ρ` has a nonzero vector fixed by the
standard Iwahori subgroup `C.iwahori`. -/
def SimilitudeIwahoriJacquetLemmaStatement : Prop :=
  ∀ {S : Type u} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {n : ℕ}
    [NeZero n] (C : SimilitudeModel.{v, w} S n) {π : Sˣ} (p : C.PositiveElementaryParameter π),
    (∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1) →
    ∀ {V : Type x} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ C.G V),
    IsAdmissible ρ → ∀ K : Subgroup (C.standardLevi p.shape),
    (∃ m : C.standardLevi p.shape,
      (C.leviIwahori p.shape).map (MulAut.conj m).toMonoidHom ≤ K) →
    fixedVectors (Jacquet.action ρ (C.standardRadical p.shape) (C.standardLevi p.shape)
      (C.standardLevi_le_normalizer p.shape)) K ≠ ⊥ →
    fixedVectors ρ C.iwahori ≠ ⊥

end Langlands.BaseChange.Unitary
