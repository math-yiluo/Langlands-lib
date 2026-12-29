# An inner form from a cocycle in the adjoint quotient

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
p. 100, uses a global adjoint cohomology class to construct an
inner form. `AdjointCocycleFormStatement` gives this descent step
over any field $F$ of characteristic zero.

Let $K$ be an algebraic closure and $q:G\to A$ an adjoint quotient
in the sense of `IsAdjointQuotient`. Thus $G$ is connected reductive
and the kernel of $q$ is its full scheme-theoretic centre. Suppose
$a$ is a locally constant cocycle of $\Gamma=\operatorname{Gal}(K/F)$
with values in $A(K)$, using the action on coefficients.

There is a connected reductive group $H$ over $F$ together with a
group scheme isomorphism $e:H_K\to G_K$. Write $\phi:H(K)\to G(K)$
for its map on points under `baseChangeCoeffEquiv`. The predicate
`IsAdjointTwist` requires
$$
\phi(\sigma h)=\operatorname{Int}(a_\sigma)(\sigma\phi(h))
\qquad(\sigma\in\Gamma,\ h\in H(K)).
$$
Here $\operatorname{Int}$ is the action `IsAdjointQuotient.innerAction`
of the quotient on $G$. It is conjugation by any lift in $G(K)$.

This follows by lifting $a$ to a cochain with central defect and
applying the projective cocycle descent of `InnerFormTwistStatement`.
The assertion starts from the adjoint cocycle. Globalization of the
cocycle, the choice of a Levi and the comparison of embeddings at
the specified completions are separate steps.
