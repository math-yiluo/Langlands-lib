# Removing the stable Levi defect in the principal term

## The conditional reduction

Arthur, *The Endoscopic Classification of Representations*, Lemma 7.3.2
(pp. 405–406), treats the nongeneric refinements of Lemmas 5.3.1 and
5.3.2. The global theorems for the complement of the elliptic family
are an implicit assumption there. Corollary 5.1.3 handles the cases
outside even degree with trivial determinant character. In the remaining
case Lemma 5.1.4 (p. 258) gives a defect through the maximal Levi $L$.
For the original group the identity takes the form

$$S(f)=\frac{m}{|X|}\epsilon(s_\psi)\Theta(f)-o\,\Lambda(f_L).$$

`LatePrincipalStatement` treats this last identity. `stable` is $S$,
`standard` is $\Theta$, `scale` is $o$, and `restrict` takes a test to
$f_L$. The group $X$, orbit coefficient $m$ and epsilon character use
the blocks of the [assembly](LateAssembly.md). The sign is evaluated at
[the Arthur element](LateArthurShift.md). The theorem proves $\Lambda=0$
and hence the stable formula for every test, conditional on the defect
identity and the inputs below. It applies to test families since only the
Levi space `M` and the functional $\Lambda$ require linear structure.

## The enlarged comparison

The [supplementary parameter](LateSupplement.md) duplicates a marked
block $i$. Use the same auxiliary places as in the assembly. At a place
detecting the doubled coordinate, the inputs are the following.

* `System.Relation` describes a comparison on compatible families after
  the local duality operation. The spectral coefficients $c(\pi)$ are
  nonnegative. The local coefficients depend on the away test, vanish on
  a specified forbidden set and give a sum supported on a finite set for
  each Hecke type. The bound is on the products with the local character.
  Both spectral index types can already incorporate outer orbits.
* `System.Separates` requires vanishing of the spectral coefficients in
  every such relation for this system. This is the part of Corollary
  3.5.3 used in the argument. Its application requires the correct test
  family, forbidden indices (including the triples with trivial last
  entry), support and invariance. The abstract condition on the system
  must be supplied separately.
* `Expansion.Contains` takes the coefficients of this very comparison
  on the composite datum. On the given tensor tests the character sum
  is $b\,A(u)\Lambda(z)$ for all $u,z$, with $b\ne0$. This is the
  supplementary summand of (5.3.4) or (5.3.21), written on the composite
  datum as in (5.4.13) or (5.4.15), pp. 294–295. In the first case $b$
  is positive and in the second case it is $1/2$. Only nonvanishing
  enters the reduction. The realization of the pure tensors and the
  decomposition on them are explicit hypotheses.

The hypotheses on these systems are imposed at every detecting place,
so existence of such a place from `Supplementary` suffices. When the
marked block has smaller degree the first factor $A$ is nonzero by a
lower-degree input. In the single-block case $A$ plays the role of
Arthur's $\Gamma$. Given pairwise inequivalence of the original local
constituents at the auxiliary places, one assumes the decomposition
$\Theta(f)=A(p(f))+\Lambda(f_L)$ for a supplied change of tests $p$,
and that $\Theta$ does not factor as a linear form through $f_L$. The
latter is the noninduction consequence needed from Proposition 7.2.1(iii)(a)
and duality on p. 406.

This reduction starts after the analytic use of the global induction
hypotheses, including the one on the nonelliptic complement. It neither
constructs the comparison in the enlarged degree nor deduces separation
or noninduction from local representation theory. It concerns the
stable defect of the principal datum. Vanishing of proper terms on the
ordinary spectral side is a [different calculation](LateProperLevi.md).
