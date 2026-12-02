# Maximality of a simple type occurring in a supercuspidal representation

`Langlands.BushnellKutzko.supercuspidalSimpleTypeMaximality` proves
`Langlands.BushnellKutzko.SupercuspidalSimpleTypeMaximalityStatement` (BK93 (6.2.1)) at
independent universes `uF`, `uρ` and `uπ` for the field, the carrier of the type and the
carrier of the ambient representation. It states the following. Let `π` be a smooth complex
representation of `GL_n(F)`, `n > 0`, that is irreducible and supercuspidal
(`GeneralLinear.supercuspidalProperty`: admissible, with subsingleton coinvariants along every
conjugate `B.conjugateUnipotent g` of the unipotent radical of a proper block parabolic). If
`π` contains the simple type `(J, ρ)`, then every `d : GLSimpleTypeData ψF ρ` exhibiting the
type has `d.period = 1`. Here `d.period` is the period `e(𝔅_β | 𝔬_E)` of the centralizer
order in kind (a) (`positiveDepth`), and the period of the original lattice chain in kind (b)
(`levelZero`).

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`: (6.2.1), printed p. 202, and the remark
after (7.3.2), printed p. 223 (PDF page = printed page + 12). That remark derives (6.2.1)
from the nonvanishing of a proper Jacquet module when the simple type is not maximal. The
Lean proof follows that argument and uses two Library theorems for the nonvanishing.

- `positiveDepthNonmaximalTypeJacquet` proves `PositiveDepthNonmaximalTypeJacquetStatement`.
  For kind (a) data with `2 ≤ e`, every smooth representation containing the type has
  nonzero coinvariants `Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)` for
  some block shape `B` with `B.parabolic F ≠ ⊤` and some `g`.
- `levelZeroNonmaximalTypeJacquet` proves the same conclusion for kind (b) data with
  `2 ≤ e`.

## Proof

Introduce the data and split on the kind of `d`. In both cases `d.period` reduces by
definition to the natural number `e` carried by the data, and the goal becomes `e = 1`.

1. **The period is positive.** In kind (a), the validity predicate `IsSimpleTypeData` records
   `e` as the period of the lattice chain of the centralizer order. In kind (b),
   `IsLevelZeroSimpleTypeData` records `e` as the period of the chain `L`. In both cases
   `LatticeChain.period_pos` gives `0 < e`. The private helper `pos_of_eq_period` applies it
   to an equation `e = 𝓛.period`; it takes the instance arguments of the chain as implicit
   arguments so that unification with the given chain determines them.
2. **Contradiction for `e ≠ 1`.** Suppose `e ≠ 1`. Then `2 ≤ e`, and the nonvanishing theorem
   for the kind of `d` yields a block shape `B` with `B.parabolic F ≠ ⊤` and an element `g`
   such that `Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)` is not a
   subsingleton. The Jacquet vanishing clause of `GeneralLinear.IsSupercuspidal`, the second
   component of the supercuspidal property of `π`, states that this space is a subsingleton.
   This contradiction proves `e = 1`.

The proof uses the Jacquet vanishing of `π` and the type containment `ContainsType π ρ`. It
does not use the irreducibility or admissibility of `π`.
