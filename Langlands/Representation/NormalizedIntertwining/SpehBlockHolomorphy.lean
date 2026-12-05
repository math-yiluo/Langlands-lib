import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.TadicUnitaryStatement

/-!
# Holomorphy of normalized intertwining operators for Speh blocks

Mœglin–Waldspurger (1989), proof of Proposition I.10, p. 639: the case in which every block
is a Speh representation `J(δ, -b, b)`. Then `e(J_k) = 1`, and if `Re(t_k - t_l) > -1` for
all `k < l`, the normalized operator `N(σ, J, ·)` is holomorphic at `t` and its values there
are nonzero. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW Proposition I.10 for Speh blocks (`ε = 1`). Let every block `J_k` be isomorphic to a
Speh representation `u(δ, ℓ)` (`Classification.SpehDatum.IsSpeh`). If `Re(t_k - t_l) > -1`
for all `k < l`, then for every `σ` the operator `N(σ, J, ·)` is holomorphic at `t` and its
values there are nonzero. -/
def SpehBlockHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ k, letI := F.canonicalTopologicalData.topology
      ∃ (d : Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData)
        (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
        (h : d.degree = B.size k),
        d.IsSpeh S ∧ Nonempty ((h ▸ S) ≅ J k)) →
    ∀ t : Fin B.length → ℂ, (∀ k l : Fin B.length, k < l → -1 < (t k - t l).re) →
    ∀ σ : Equiv.Perm (Fin B.length),
      IsNormalizedHolomorphicAt F ψ ν σ J t ∧
        ∀ A, IsNormalizedValue F ψ ν σ J t A → A ≠ 0

end Langlands.NormalizedIntertwining
