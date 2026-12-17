import Langlands.Ngo.LinearSpringer.BLattice
import Mathlib.LinearAlgebra.Basis.Defs

/-! # The canonical basis of the branch quotient -/

universe u

namespace Langlands.Ngo.LinearSpringer

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

/-- The point-group sequence of Ngô §3.6.2 with coordinates indexed by the connected
components of the spectrum of the normalization. A basis vector is represented precisely
by the generators of the maximal ideal of the corresponding branch. -/
def BranchBasisStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)), P.Monic →
    0 < P.natDegree → (genericPolynomial P).Separable →
    orderUnits P ≤ normalizationUnits P ∧
    ∃ (v : ((E P)ˣ ⧸ normalizationUnits P) ≃* Multiplicative (Branch P → ℤ))
      (w : ((E P)ˣ ⧸ orderUnits P) →* Multiplicative (Branch P → ℤ))
      (b : Module.Basis (Branch P) ℤ (Additive ((E P)ˣ ⧸ normalizationUnits P))),
      (∀ x : (E P)ˣ, w (QuotientGroup.mk x) = v (QuotientGroup.mk x)) ∧
      Function.Surjective w ∧
      w.ker = (normalizationUnits P).map (QuotientGroup.mk' (orderUnits P)) ∧
      (∀ x : (E P)ˣ ⧸ normalizationUnits P, ∀ c : Branch P,
        b.repr (Additive.ofMul x) c = (v x).toAdd c) ∧
      ∀ c : Branch P, ∃ m : PrimeSpectrum (normalization P),
        m.asIdeal.IsMaximal ∧ ConnectedComponents.mk m = c ∧
        (∀ p : PrimeSpectrum (normalization P),
          p.asIdeal.IsMaximal → ConnectedComponents.mk p = c → p = m) ∧
        ∀ x : (E P)ˣ, (QuotientGroup.mk x : (E P)ˣ ⧸ normalizationUnits P) = (b c).toMul ↔
          ∃ y : normalization P, y.val = x.val ∧ Ideal.span {y} = m.asIdeal

end Langlands.Ngo.LinearSpringer
