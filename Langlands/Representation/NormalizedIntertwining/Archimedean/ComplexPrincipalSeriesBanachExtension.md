# Banach extensions for complex minimal principal series

The theorem `complexPrincipalSeriesBanachExtension` proves
`ComplexPrincipalSeriesBanachExtensionStatement`. For a minimal principal
series of \(\mathrm{GL}_n(\mathbb C)\), a compact and Lie intertwiner from
the compact-finite vectors into the genuine smooth vectors of a jointly
continuous Banach representation extends to all smooth standard vectors.
The map into the underlying target Banach space is group equivariant and
is bounded by finitely many right-derivative norms on \(U(n)\).

## The compact degree bound

`ComplexStandardCompactFinite` identifies the compact-finite standard
module with the compact-finite part of the genuine smooth carrier of
the supremum-norm compact model. `ComplexStandardCompactDirac` supplies
a fixed compact-finite seed whose rescaled diagonal translates approach
evaluation at the identity on inverse-phase polynomial tests. Diagonal
Haar projection equips the convolution tests with that phase, and the
unitary polynomial Lipschitz bound controls the convolution error by a
constant times \((1+d)^2/t\) in degree \(d\).

`ComplexStandardCompactTransfer` realizes the weighted compact orbit in
both Banach carriers at once. The proof uses the group-invariant norm
closure of the paired image. A scalar functional detecting a nonzero
quotient class would give analytic coefficients intertwining the real
Lie derivatives and vanishing at the identity. Analytic uniqueness
rules this out. The weighted average is compact-finite, so admissibility
puts it back in the algebraic image. `ComplexPrincipalSeriesDegreeBound`
inverts the convolution on each degree space at a scale proportional to
\((1+d)^2\), and polynomial growth of the translates bounds the
intertwiner on that space.

## Extension in the derivative topology

`ComplexPrincipalSeriesWordBound` converts the degree bound into a
finite word-seminorm estimate. Central unitary polynomial averages
preserve the degree filtration and commute with the chosen skew-Hermitian
directions. Their first moment bound controls the approximation error
using first derivatives. Applying the polynomial filtration estimate
gives the bound by finitely many derivative words.

The entry module uses the word estimate and the Lie intertwining
identities to prove continuity into the genuine smooth target, coordinate
by coordinate. Compact finiteness is dense in the source derivative
topology, and the target derivative carrier is complete. The continuous
linear extension therefore exists, and both the Lie identities and the
underlying word bound extend by density. Each real exponential path
intertwines by `map_representation_of_differentiable_path`. The subgroup
of elements that intertwine contains an identity neighborhood by the
local exponential theorem. This open subgroup is the whole group by
connectedness of the complex matrix unit group.

Finally the compact smooth equivalence and the empty-word coordinate
give the required map into the target Banach space. The proof identifies
each source word coordinate with the compact restriction of the
corresponding scalar right derivative. A common bound \(B\) for the
selected words on \(U(n)\) therefore bounds their sum by the number of
words times \(B\). For rank zero the proof uses the field-independent
trivial-group case in `RealPrincipalSeriesBanachExtension`.

The polynomial control by translated seeds follows the method of
Bernstein–Krötz, *Smooth Fréchet globalizations of Harish-Chandra
modules*, Theorem 8.1 and §12.1.4. The implemented compact argument
uses the trailing-minor seed and the unitary degree filtration to
obtain the finite derivative estimate used for the extension.
[Bernstein–Krötz, arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3)
