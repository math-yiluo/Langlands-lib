# Compact averages for ordered Jacquet characters

`Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedDeepStatement`
is a conditional reduction of the character part of [ordered lifting](OrderedLifting.md)
to [deep translation on a Jacquet quotient](../../Representation/Jacquet/DeepTranslate.md).
Hiraga, *On functoriality of Zelevinski involutions*, Theorem 5.6,
pp. 1641–1642, compares characters at large central powers. The test
formulation here uses compact averages and the actual normalized Jacquet
functor. The reduction to these averages is internal.

## One cut

Let $H$ be the open acting subgroup in the packet group $G$ and let
$M,U$ be the Levi subgroup and radical of the cut $C$ in $H$.
Use the restriction of the packet Haar measure to $H$ and the specified
measure $dm$ on $M$. Write $b$ for an element of the center of $M$.
For a Levi test $f$, `C.Level b f` is a `Jacquet.DeepLevel` for the inclusion
of $M$ into $H$, with radical $U$ and the inverse half modulus $\delta_U^{-1/2}$.
In particular it specifies a compact open subgroup, contraction data,
triviality of the weight on the Levi level and bi-invariance of $f$ there.

`C.deep T n` uses the right action of the weighted Levi test
$m\mapsto\delta_U(m)^{-1/2} f(b^{-n}m)$ on the mass-one level indicator
and extends the result by zero from $H$ to $G$. Assuming
`Jacquet.DeepTranslateStatement`, the first conclusion asserts that for each
irreducible label $\pi$ whose normalized Jacquet module of the restriction
is admissible, and each such level $T$, eventually
\[
  \Theta_\pi(C.\mathrm{deep}(T,n)) =
  \Theta_{r_U(\pi|_H)}(f(b^{-n}\cdot)).
\]
The restriction and the quotient both refer to the chosen model of $\pi$.

## Ordered tests

The second conclusion under the same hypothesis is `L.CompactAverages →
L.Character` for a family of lifts at one ambient cut. On the source
`CompactAverages` requires eventual equality to a test of the above form
for each supported Levi test. On the target, write the central element
$d_z=(b_z,c_z)$ with both coordinates central. For each product Levi test
$k$ one must have a finite expression $k=\sum_j f_j\otimes h_j$ and levels
$T_j,U_j$ for the two cuts $C,E$ at the target of $z$, such that eventually
\[
  L.\mathrm{target}(z,n,k) = \chi_z^n \sum_j
    C.\mathrm{deep}(T_j,n)\otimes E.\mathrm{deep}(U_j,n).
\]
The levels and decomposition are fixed as $n$ varies. Character thresholds
can depend on the irreducible labels. The product comparison uses the two
normalized Jacquet characters on the translate by $d_z^n$ with the same
scalar $\chi_z^n$. Existence of such levels and the orbital expansion of the
lifts are separate geometric questions.
