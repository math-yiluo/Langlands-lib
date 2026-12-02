import Langlands.BushnellKutzko.LevelZeroNonmaximalTypeJacquetProof
import Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetProof
import Langlands.BushnellKutzko.SupercuspidalSimpleTypeMaximalityStatement

/-! # Maximality of a simple type occurring in a supercuspidal representation

BK93 (6.2.1), by the argument of the remark after (7.3.2), printed p. 223: a simple type with
period at least two in a smooth representation produces nonzero coinvariants along the
unipotent radical of a conjugate of a proper block parabolic, which contradicts the Jacquet
vanishing of a supercuspidal representation. -/

namespace Langlands.BushnellKutzko

universe uF uρ uπ uO uK uV

/-- The period of a lattice chain is positive, with the instance arguments determined by
unification. -/
private theorem pos_of_eq_period {O : Type uO} {K : Type uK} {V : Type uV} {_ : CommRing O}
    {_ : Field K} {_ : Algebra O K} {_ : AddCommGroup V} {_ : Module K V} {_ : Module O V}
    {_ : IsScalarTower O K V} {𝓛 : LatticeChain O K V} {e : ℕ} (he : e = 𝓛.period) : 0 < e :=
  he ▸ 𝓛.period_pos

/-- **BK93 (6.2.1).** If an irreducible supercuspidal representation of `GL_n(F)` contains a
simple type, then every choice of data exhibiting the type has period one: the period of the
centralizer order in kind (a) and of the original lattice chain in kind (b). -/
theorem supercuspidalSimpleTypeMaximality :
    SupercuspidalSimpleTypeMaximalityStatement.{uF, uρ, uπ} := by
  intro F _ _ _ _ n hn ψF J ρ d π hπ hc
  have key : ∀ (B : GeneralLinear.BlockShape n) (g : GeneralLinear n F), B.parabolic F ≠ ⊤ →
      ¬ Subsingleton (Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)) → False :=
    fun B g hB hns => hns (hπ.2.2 B hB g)
  cases d with
  | positiveDepth S q e h =>
    change e = 1
    have hpos : 0 < e := by
      have h' := h
      obtain ⟨-, -, -, _, he, -⟩ := h'
      exact pos_of_eq_period he
    by_contra hne
    obtain ⟨B, g, hB, hns⟩ :=
      positiveDepthNonmaximalTypeJacquet F n hn ψF J ρ S q e h (by omega) π hc
    exact key B g hB hns
  | levelZero L e h =>
    change e = 1
    have hpos : 0 < e := pos_of_eq_period h.2.1
    by_contra hne
    obtain ⟨B, g, hB, hns⟩ := levelZeroNonmaximalTypeJacquet F n hn J ρ L e h (by omega) π hc
    exact key B g hB hns

end Langlands.BushnellKutzko
