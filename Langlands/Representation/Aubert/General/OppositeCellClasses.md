# Volume-normalized classes of opposite cells

Let \(P=MN\) be a semidirect decomposition with \(N\) closed, and let \(U\)
be a closed subgroup normalized by \(M\), with \(P\cap U=\{1\}\). Assume the Levi projection
\(P\to M\) is continuous and there is a cofinal family of compact open
subgroups \(K\) that factor as \((K\cap P)(K\cap U)\). Smoothness gives a
level in this family where \(P\cap K\) fixes an inducing vector \(t\)
under the normalized inducing action. Fix a regular Haar measure on \(U\).
The map uses the class of the section supported on \(PK\) with value \(t\)
at the identity, divided by the volume of \(K\cap U\).

On passing to a smaller level, both the class in the \(U\)-coinvariants
and its normalizing volume change by the same finite index. A common
smaller level proves independence of the choice and allows addition and
scalar multiplication to be checked at one level.

A Levi translate of the section is a section on the conjugate level.
The volume on this level scales by the Haar modulus of conjugation on \(U\).
When the normalized induction and Jacquet characters have the opposite
modulus balance, this scaling cancels their product. The resulting map
from the inducing representation to the normalized \(U\)-Jacquet module
is a Levi intertwiner.

The cell sections and their finite-index relation are constructed in
`Langlands.Representation.Aubert.General.SecondAdjointnessCell`.
Renard's second adjunction provides the context for the construction of
the normalized Levi map. See `renard-2026-representations-groupes-reductifs-padiques`,
VI.9.6, equation (VI.9.6.1), French edition dated 9 July 2026,
printed pp. 201–205.
