# Integral on exchanged Levi constituents

This specializes the paired integral formula to a coefficient of the full
Levi in the component model for AGIKMS (arXiv:2410.13504v3, §§1.2–1.3,
§1.7 and Appendix A.6). Let $V$ be the chosen closed constituent of the
special Levi restriction. Suppose the action $D$ of the Levi reflection
maps $V$ onto its orthogonal complement. Write $i$ for inclusion and $p$
for orthogonal projection to $V$.

`Realized.exchangeValues` recombines a $V$-valued function $f$ using a
continuous linear correction $B$ on $V$ by

$$g\longmapsto i f(g)+D i B f(g\epsilon).$$

This linear map commutes with left translation. Its composition with
pointwise projection is the identity, since $p i=1$ and $p D i=0$.
In particular the reconstruction is injective. For the input section
$F$, `exchange_input` recovers $F$ from the projected section with
identity correction by the inverse law of `exchange`.

Assume the inducing twist $\nu$ is reflection invariant and the split
part acts on $V$ with exponent $\xi$. Use the special operator at
$\nu+\xi$ on the zero Levi restriction $\sigma$ of $V$. In the presence
of a `WeylReflection` with correction $m$ and invariant quotient measure,
`exchange_integral` applies `paired_inc` to $i$ and $Di$. It proves the
full Bochner integral formula with the pushed measure, reconstructing the
lifted output with $B=\sigma(m^{-1})$. For the negative representative,
`exchange_outer_integral` applies `paired_outer` with the reflected
coefficient and exponent, including the reflected action in $B$. Both
statements assume the corresponding special integral realization. The
formulas specify full coefficient values at every group element.
