# Combining principal and lower orbital terms

`Langlands.Endoscopy.SplitBC.splitFiniteCone` proves
`SplitFiniteConeStatement`. The regular terms come from
`splitPrincipalFamily`, the proof of `SplitPrincipalFamilyStatement`. The
lower terms come from the two hypotheses of the statement on lower orbits:
the set of rational orbits of `LowerNilpotent` points is finite, and each
such point carries a distribution satisfying `Generic.QuotientOrbital` for
the given measure on $G$. Both hypotheses are used as stated.

## Maximal and lower index

Let $d$ be the defining dimension `size b n`. For a nilpotent $Z$ in the
Lie algebra the characteristic polynomial minus $X^d$ is a nilpotent
polynomial (`Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent`), hence
zero over a field, and Cayley–Hamilton gives $Z^d=0$. So the nilpotent
cone is the zero set of the continuous map $Z\mapsto Z^d$ and is closed.

If some power $Z^k$ with $k<d$ vanishes, then $d>0$ and $Z^{d-1}=0$, so
$Z$ is `LowerNilpotent`. Otherwise $Z^k=0$ holds exactly when $k\ge d$,
which is the maximal-index condition in `SplitPrincipalFamilyStatement`.

## Construction of the germ

The Lie algebra is finite dimensional over $F$ with the module topology,
hence Hausdorff, locally compact and totally disconnected. The group is
second countable and locally compact. `NilCone.commutes_smul` records that
the adjoint action commutes with field scalars:
$g(aZ)g^{-1}=a\,(gZg^{-1})$.

`splitPrincipalFamily` gives continuity of the action, a finite index type
$O$, an index $r_0$ and orbit terms $A_r$. The representative of $A_{r_0}$
is $X$ and its distribution is the orbital integral at $X$ with $\nu$.
Distinct terms satisfy `OtherRegular` relative to each other. Each
representative has maximal index, each distribution is invariant with
support the orbit closure and is square homogeneous of dimension $2n^2$.
Each nilpotent of maximal index lies in the orbit of exactly one
representative.

The lower index type $K$ is the finite range of the orbit map on
`LowerNilpotent` points. For each orbit $j$ in $K$ choose a representative
$Z_j$ with orbit $j$, and use the second hypothesis to choose a distribution
$B_j$ with `Generic.QuotientOrbital dg Z_j B_j`. The lower dimension $d_j$
is the rank of $M\mapsto Z_jM-MZ_j$ on the Lie algebra.
`Generic.splitLowerRank` gives $d_j<2n^2$, the field `smaller` of
`CharacterGerm`. Both coefficient arrays are zero.

## The conclusions

The dimension is $2n^2$ by construction, and the distinguished regular term
is the orbital integral at $X$. For $r\ne r_0$, `OtherRegular` relative to
$X$ is the pairwise property of the principal family at $(r_0,r)$.

For a lower term, $Z_j$ is nilpotent since $Z_j^{d-1}=0$, and the quotient
orbital data express $B_j$ as an orbital integral at $Z_j$. If $X$ lay in
the orbit of $Z_j$, then `CyclicConjugacy.power_eq_zero_iff`, which says
that conjugate elements have the same vanishing powers, would give
$X^{d-1}=0$. This contradicts the maximal index of $X$ since $d>0$. Hence
$B_j$ satisfies `OtherNilpotent` relative to $X$.

The regular homogeneities come from the principal family. For the lower
ones, `Generic.splitNilpotent` gives `Generic.OrbitModulus` at $Z_j$ with
exponent $d_j$. `Generic.orbitScaling` combines it with the quotient
orbital data to give square homogeneity of $B_j$ of dimension $d_j$.

For `FiniteCone`, the private lemma `NilCone.assemble` takes
representatives of all regular and lower terms whose orbits cover a closed
set $N$, together with `Generic.OrbitSupport` for every term: support equal
to the orbit closure and invariance. The finite set in `FiniteCone` is the
image of the combined representative map. At each of its points the lemma
chooses a term with `Generic.OrbitSupport` there. Such a term is supported
on the orbit closure, and the orbit lies in that closure, which is its
support. For the nilpotent cone the cover follows from the dichotomy above:
a nilpotent of maximal index lies in the orbit of a principal
representative, and a lower one lies in the orbit of $Z_j$ for $j$ its own
orbit. Conversely the points of these orbits are nilpotent, because
conjugation preserves the vanishing of powers. The principal family gives
`Generic.OrbitSupport` for the regular terms. `Tempered.orbitSupport`, the
proof of `OrbitSupportStatement`, gives it for each $B_j$ from the
quotient orbital data.

## Further remarks

`NilCone.lower_finite`, which the proof does not use, derives the
finiteness hypothesis on lower orbits from finiteness of the set of all
rational nilpotent orbits. The zero coefficient arrays can be replaced by
`CharacterGerm.withCoefficients`, which keeps all the orbit data.
