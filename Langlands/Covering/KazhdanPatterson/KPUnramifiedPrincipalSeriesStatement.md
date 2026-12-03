# The unramified line in a genuine principal series

`KPUnramifiedPrincipalSeriesStatement` gives the canonical-extension paragraph
and Lemma I.1.3 of Kazhdan–Patterson. Let \(F\) be nonarchimedean local,
\(r,n\geq 1\), and assume that \(F\) contains a primitive \(n\)-th root of
unity. The image of \(n\) in \(F\) is nonzero and the residue-normalized
absolute value satisfies \(|n|_F=1\). Use the arithmetic Hilbert symbol \(H\)
or its inverse according to convention. The input specifies a central
Steinberg kernel for \(\mathrm{SL}_{r+1}(F)\) and a homomorphism to \(\mu_n(F)\)
with root defects \(H(x,y)^{-1}\). It gives the parameter-\(c\) cover by
`steinbergKPCocycle`, equivalent to `kpPullbackCocycle` with the determinant
correction for the same data. The coefficient exponent follows from
membership in the roots of unity, and the diagonal formula used in the
statement is supplied by `steinbergKPCocycle_diagonal` and the Hilbert-symbol
interchange law.

## Integral splitting and canonical torus subgroup

Write \(K=\mathrm{GL}_r(\mathcal O_F)\). The supplied `LocalSplitData` \(D\)
has domain \(K\), and `IsKPNormalizedIntegralSplitData` requires the three
restrictions of Proposition 0.1.3. On integral diagonal matrices and
permutation matrices the lift agrees with the normalized coordinate section.
On the integral upper unipotent subgroup it agrees with the unique split
radical because it has the same projection and lies in the range of that
splitting. The image \(K^*=D.\mathrm{lift.range}\) is compact by continuity
of the section on \(K\) and open by the local splitting topology. These
properties are proved by `IsKPNormalizedIntegralSplitData.compact_open`.

The homomorphism `torusUnits`, also denoted by `kpTorusCoordinates` in
the principal series, gives the diagonal entries of the projection.
`diagonalUnits_kpTorusCoordinates` expresses `torusDiagonal_torusUnits`
using the diagonal matrix constructor `diagonalUnits`. Put
\[
 \Gamma_1=\mathcal O_F^\times(F^\times)^n,
 \qquad \Gamma_2=\mathcal O_F^\times(F^\times)^{\,n/\gcd(n,r-1+2rc)} .
\]
The gcd uses the absolute value of the integer in its second slot.
`kpTameInducingSubgroup` is the preimage under the diagonal map of the tuples
\((\delta t_i)_i\) with \(\delta\in\Gamma_2\) and \(t_i\in\Gamma_1\). This is
the subgroup from the application of Proposition 0.3.1 in §I.1. An inducing
datum satisfies `IsCanonicalTame` when its maximal abelian subgroup is this
subgroup and its character is trivial on its intersection with \(K^*\).

## Character conditions and conclusions

Let \(\omega\) be a continuous complex character of the centre of the covered
torus whose coefficient restriction is the fixed faithful character. The
condition `IsKPUnramifiedCentralCharacter` says the power pullback
\(t\mapsto\omega(s(t^n))\) on the ordinary diagonal group is trivial on
integral diagonal matrices. The condition `IsKPNormalizedCentralCharacter`
says \(\omega\) is trivial on the intersection of \(K^*\) with the centre of
the ambient cover. The latter is viewed inside the covered torus, as in the
source's scalar description of the centre.

The proposition states that there is a unique canonical tame inducing datum
with central restriction \(\omega\). For every choice of maximal abelian
inducing subgroup and continuous extension of \(\omega\), its normalized
principal series has a one-dimensional \(K^*\)-fixed subspace. This dimension
is the rank of the actual invariant submodule over \(\mathbb C\). For the
canonical tame extension, there is exactly one vector in that line with
scalar value one at the identity. Scalar value is evaluation at the
identity of the outer induced function and then at one in the torus function, giving
the source's \(v_0(\omega')\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §0.1, pp. 38–44 (PDF pp. 5–11), for the extension, its centre
and Proposition 0.1.3 on the integral splitting, Proposition 0.3.1,
pp. 55–56 (PDF pp. 22–23), for the scalar-tuple subgroup, and §I.1,
pp. 57–60 (PDF pp. 24–27), for power pullback, unramified and normalized
characters, the canonical extension and Lemma I.1.3. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
