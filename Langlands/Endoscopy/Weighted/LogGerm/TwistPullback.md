# Pulling back a logarithmic expansion along the split torus map

`Langlands.Endoscopy.Weighted.LogGerm.TwistPullbackStatement` isolates the
calculation for one induced datum in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.4.7(4)–(6), pp. 308–309 and the constant
comparison in II.4.8, p. 309. See also II.3.1, pp. 276–278 for admissible domains
and II.4.6, pp. 306–307 for separation. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Characters and orbit sums

Use split coordinates over a characteristic-zero nonarchimedean local field
$F$. Given integers $D_{ji}$ for $i\in I$, $j\in J$, the map `torusMap D` is
\[
   \xi(a)_j=\prod_i a_i^{D_{ji}}.
\]
The transpose sends a character $\alpha'$ to the character with entries
$\sum_j D_{ji}\alpha'_j$. The two versions are `pullChar` over the integers and
`pullReal` over the reals. `eval_torusMap` proves compatibility with evaluation
by interchanging the products and adding the exponents for each coordinate.

`TwistRoots F S S' D` requires injectivity of this real linear map. It assumes
the following root data on the two split tori. There is a finite set $B$ with
permutation $\theta$ and restriction vectors $r_\beta\in\mathbb Z^I$ constant on
$\theta$-orbits. In the application $B$ indexes the absolute roots and the source
torus lies in the connected fixed torus. Every $\alpha'\in S'$ pulls back to
\[
  \sum_{k=0}^{n_\beta-1}r_{\theta^k\beta}
  \quad\text{or twice this sum},\qquad
  n_\beta=\min\{n>0:\theta^n\beta=\beta\},
\]
for some $\beta$ with $r_\beta\in S$. These two alternatives encode the root
comparison on p. 308 after restriction. This is a hypothesis about the
characters. Identifying them from a pinned endoscopic datum is a separate step.
The residue characteristic $p$ must exceed five and divide none of the periods.
The bound includes the small primes excluded in II.4.6. Of those exclusions,
only $p\ne2$ is needed to pass from a period to twice the period.

`restrictedNorm_eq` proves by iteration that the sum is $n_\beta r_\beta$.
`TwistRoots.power` uses periodicity of a permutation of a finite set and
primality of $p$ to obtain $m>0$ prime to $p$, equal in the proof to $n_\beta$
or $2n_\beta$. It gives both the character equality $D^t\alpha'=m r_\beta$
and $\alpha'(\xi(a))=r_\beta(a)^m$ at every point.

## Analytic assertion

For the residue-normalized absolute value set $d(a)=\sum_i|a_i-1|_F$, and
similarly for $d'$ on the target. With the conventions of
[LogGerm](../LogGerm.md), the statement asks for continuity of $\xi$, a
`RootPullback` including preservation of independence, both `IsRadius` facts,
`Controls` for the radii and admissible domains, and eventual preservation of
general position. General position means that every listed root takes value
different from one. These conclusions are to follow from the matrix and root
hypotheses alone.

The statement further asserts that an `Expansion` of $f$ on the target with
constant $c$ gives an `Expansion` of $f\circ\xi$ with the same constant. For
$g$ with expansion of constant $e$ on the source, generic equality of
$f\circ\xi$ and $g$ gives $c=e$ under `UniqueModuloError` and
`SeparatesConstants` on the source. The intended analytic inputs are the
four parts of [logGermTransfer](../LogGermTransferProof.md). The last assertion
keeps the two rigidity hypotheses explicit. The statement does not assert
that any given geometric distribution has an expansion or that its constant
has the required unshifted value. Those identifications and the weighted sum
over induced data enter separately in II.4.7.
