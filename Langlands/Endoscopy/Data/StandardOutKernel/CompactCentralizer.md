# Compact subgroups in a reductive matrix model

Let $D$ be the dual subgroup `L.dual` of a matrix L-group satisfying
`L.IsReductiveModel`. The two results here apply the real reductive group
formalism to the given complex matrix realization.

## Real polynomial equations

`IsReductiveModel.exists_realReductiveGroup` exhibits a linear real
reductive group structure on $D$ in the algebra $M_n(\mathbb C)$ over
$\mathbb R$. Its map to the units is the original inclusion.

The Cartan involution on `glComplex n` sends $g$ to $(g^{-1})^*$, which
lies in $D$ for $g\in D$ by the subgroup and conjugate transpose
hypotheses. The real polynomial envelope of $D$ inside $\mathrm{GL}_n(\mathbb C)$
is $D$ itself. Indeed, the real and imaginary parts of a complex polynomial
in the entries are real polynomial functions in the sense of
`Langlands.RealReductive.polynomialFunctions`. Induction on the polynomial
uses that the two parts of each coordinate are real linear functionals,
and uses the component formulas for complex addition and multiplication.
An element of the envelope therefore satisfies both parts of each complex
polynomial equation of $D$ and lies in $D$ by `MatrixLGroup.Algebraic`.
Since $D$ is open in its own envelope, `reductiveOfOpenEnvelope` gives
the desired structure.

## The connected centralizer

`IsReductiveModel.mem_connectedCentralizer_of_compact` proves
$Z_D(Z_D(s)^\circ)\subseteq Z_D(s)^\circ$ whenever $s$ lies in some
compact subgroup $H\le D$. Connectedness of $D$ is supplied by
`MatrixLGroup.connected`. Regard $H$ as a compact subgroup of $D$ with
the subspace topology. By `Langlands.RealReductive.compactSubgroupConjugate`
there is an $a\in D$ with $a^{-1}Ha$ in the maximal compact subgroup of
the real reductive realization. The inclusion for $u=a^{-1}sa$ follows
from `RealReductiveGroup.mem_connectedCentralizer_of_commute` in
`Langlands.Representation.RealReductive.CompactDoubleCentralizer`.

Conjugation by $a$ is continuous, preserves $D$ and fixes the identity,
so it maps $Z_D(u)^\circ$ into $Z_D(s)^\circ$. If $g\in D$ centralizes
$Z_D(s)^\circ$, then $a^{-1}ga$ centralizes $Z_D(u)^\circ$ and hence
belongs to it. Conjugating back gives $g\in Z_D(s)^\circ$.
