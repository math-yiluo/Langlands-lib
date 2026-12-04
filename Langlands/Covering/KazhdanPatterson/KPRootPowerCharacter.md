# Root characters of the covered diagonal torus

Fix a field \(F\), a rank \(r\), a commutative coefficient group \(A\),
a natural number \(n\), and an integer \(c\). Assume every \(a:A\) satisfies \(a^n=1\). Let \(B:F^\times\times F^\times\to A\)
be bimultiplicative and let \(\sigma\) be a central two-cocycle on
\(\mathrm{GL}_r(F)\) with values in \(A\). On the diagonal torus assume
\[
 \sigma(\operatorname{diag}(t),\operatorname{diag}(u))
   = \operatorname{torusPairing}(B,c)(t,u)
   = \left(\prod_{i<j} B(t_i,u_j)\right) B(\det t,\det u)^c.
\]
Here the determinant factor multiplies the product over pairs. The covered
torus \(\widetilde T\) is the `leviPreimage` of `BlockShape.singletons r`.
The normalized coordinate section is \(s(g)=(1,g)\).

## The power section and the root character

`kpTorusPowerSection` is the group homomorphism from diagonal unit tuples to
\(Z(\widetilde T)\) given by
\[
 t\longmapsto s(\operatorname{diag}(t)^n).
\]
The diagonal cocycle is one if either tuple is an \(n\)-th power. In each
variable the corresponding value of the pairing is an \(n\)-th power in \(A\).
This gives the multiplication formula for the section on those powers. The
ordinary torus is abelian, and the same vanishing in both variables makes each
section value commute with every lift of a diagonal element.

For indices \(i\ne j\), `kpRootDiagonal` sends a field unit \(x\) to the
unit tuple with entries \(x\) at \(i\), \(x^{-1}\) at \(j\), and one elsewhere.
The definition uses the product of the two single-coordinate homomorphisms,
with the second inverted, so it also gives the trivial homomorphism for equal
indices. Write \(\alpha^\vee_{ij}(x)\) for the corresponding diagonal matrix.
For a complex character \(\omega\) of \(Z(\widetilde T)\),
`kpRootPowerCharacter` composes that cocharacter, the power section and
\(\omega\). Thus its value is
\[
 \omega_{ij}^n(x)=\omega\bigl(s(\alpha^\vee_{ij}(x)^n)\bigr).
\]
The coefficients of the cocharacter are raised to \(n\) before the section is
applied. The inducing character on a maximal abelian subgroup can be restricted
to the centre before taking this root character.

## Local topology and exceptional characters

For the topological assertions \(F\) is nonarchimedean local, \(A=\mu_n(F)\),
\(n\) is nonzero in \(F\), and `LocalSplitData` for the cover projection
supplies the topology. `continuous_kpTorusPowerSection` uses the open
neighbourhood of the identity where each coordinate is an \(n\)-th power and the
corresponding matrix belongs to the domain of the local splitting. On this
neighbourhood take the lift of the diagonal matrix given by the splitting.
Its \(n\)-th power equals the power section since all factors of the cocycle
are one on the powers of that matrix and the \(n\)-th power of its coefficient
is one. This proves continuity at the identity and then on the torus. By
composition, `continuous_kpRootPowerCharacter` gives continuity for any
continuous \(\omega\) on the centre with its subspace topology.

`kpAbsoluteValueCharacter` is the residue-normalized absolute value of \(F\)
on \(F^\times\), embedded into \(\mathbb C^\times\). For a uniformizer it has
value \(q^{-1}\) with \(q\) the residue-field cardinality.
`IsKPExceptionalCharacter` says that \(\omega_{ij}^n\) equals this character
for each positive simple root, expressed by \(j=i+1\). This predicate uses the
algebraic characters. The continuity assertion applies when the central
character is continuous.

## Kazhdan–Patterson instance

In the source, \(F\) contains all \(n\)-th roots of unity and the torus cocycle
with its preferred section has the formula above for the Hilbert symbol \(B\)
in the source's convention and the twist \((\det,\det)^c\). For the Library's `steinbergKPCocycle` instance, a primitive-root witness
provides the arithmetic Hilbert symbol in the chosen convention. The homomorphism
from the Steinberg kernel to \(\mu_n(F)\) has symbol \(B^{-1}\). `steinbergKPCocycle_equiv` compares its coordinates to the
`kpPullbackCocycle` of the same pushout with the same parameter \(c\).
`steinbergKPCocycle_diagonal` gives the required diagonal formula from that
Steinberg-symbol relation and skew-symmetry of \(B\). The local topology uses
an open splitting as in Proposition 0.1.2 and the construction on p. 43.

The algebraic definitions here apply to any central cocycle with the indicated
diagonal formula. The source's \(\omega^n(h)=\omega(s(h^n))\) in §I.1 is the
composition with `kpTorusPowerSection`. The two nontrivial coordinates in §I.2
then give `kpRootPowerCharacter`, and the exceptional condition on p. 71 gives
`IsKPExceptionalCharacter`. The continuity proof uses the bilinear torus formula
and openness of local unit powers.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §0.1, pp. 39, 41–43 (PDF pp. 6, 8–10), for the torus section,
determinant twist and open-splitting topology. See §I.1, pp. 57–59 (PDF
pp. 24–26), for the torus centre, inducing character and power pullback, and
§I.2, pp. 62 and 71 (PDF pp. 29 and 38), for the root and exceptional
characters. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

`leviEmbedding_singletonLevi_eq_diagonalUnits` identifies the singleton block embedding with the diagonal matrix of the given units.
