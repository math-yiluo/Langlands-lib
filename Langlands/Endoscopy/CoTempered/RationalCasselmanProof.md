# Evaluating the normalized exponent on the scalar cocharacter

The argument for `rationalCasselman` concerns the tempered implication of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem C.1.3 p. 167, in the application on
p. 125 to Lemma 7.2.3. See `RationalCasselman` for the precise scope of the
connected realization and the comparison with the source.

## From a scalar action to a normalized real part

Fix the parabolic, Levi, radical and split component $A$ of a realized Levi
block. Write $c$ for its scalar cocharacter. In
`ClassicalLevi.RationalData.exists_exponent_of_scalar` the input is a nonzero
subquotient of the normalized Jacquet module of the rational pullback.
`temperedSubquotientScalar` finds a normalized Jacquet exponent $\chi$ whose
value agrees with every scalar action on that subquotient. This is a
character of all of $A(F)$, even though we will use only one scalar action.

Take $x\in F^\times$ of valuation one, $t=c(x)$, and suppose that the action at
$t$ is scalar with modulus $|x|_F^b$. Write $q_F$ for the cardinality of the
residue field and $\lambda$ for the normalized real part of $\chi$. The
exponent has open kernel, so the normalized norm formula and the valuation
of $c(x)$ give
$$
 q_F^{-\langle\lambda,1\otimes c\rangle}
  = |\chi(t)| = |x|_F^b = (q_F^{-1})^b = q_F^{-b}.
$$
As $q_F>1$, injectivity of this real exponential gives
$\langle\lambda,1\otimes c\rangle=b$.

Temperedness supplies a compatible root presentation and places $\lambda$
in the nonnegative cone of the restricted positive roots. By `orientation`,
the dynamic unipotent subgroup for $c$ is the given radical. Thus
`cocharacterEvaluation_pos_of_mem_restrictedRoots` gives strict positivity
on each generator. Linearity gives $b\geq 0$ on the cone, including its
vertex. This applies to the full real part with no projection that could
discard a split central component.

## The twisted constituent

`ClassicalLevi.RationalData.exists_exponent_of_occursTwist` unpacks an actual
occurrence. The equivalence `occurs_point_iff` for the literal point images gives an
irreducible tensor pulled back by `pointEquiv` and a surjection onto it from
a subrepresentation of the rational Jacquet module. Irreducibility makes the
tensor space nonzero via the associated simple module over the group algebra.

Surjectivity of the normalized valuation gives an $x$ as above. The realization sends
$c(x)$ to $(xI_k,1)$ in the Levi coordinates. On this element `detTwistScalar`
gives the scalar action, using the unitarizable irreducible supercuspidal
factor, and computes its modulus as
$$
 |\det(xI_k)|_E^s = |x|_E^{ks} = |x|_F^{[E:F]ks}.
$$
Here the topology of $T$ agrees with the module topology on $E$. Hence the
preceding comparison gives an actual exponent with evaluation $[E:F]ks$ and
$0\leq [E:F]ks$. Both the finite field-extension degree and the block size
are strictly positive, so $0\leq s$. In particular the quadratic case has
multiplier $2k$ even for a ramified extension.

Finally `rationalCasselman` applies this calculation to the parabolic and the
Levi block supplied by each `ClassicalParabolics.OccursTwist`. The result has
the type required by `FirstWitnessRealization.ofSpectrum` for its `casselman`
argument.
