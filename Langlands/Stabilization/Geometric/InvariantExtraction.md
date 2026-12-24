# Identifying the invariant input by its form

Arthur, *A stable trace formula I. General expansions*, §2, (2.6)–(2.7)
on p. 30 and (2.8)–(2.11) on pp. 31–35, gives two invariant expansions.
Their coefficients are used on the right of (7.2) and (7.4) in §7. The
orbital form is the $M=G$ term of the invariant geometric expansion.
The elliptic form is defined on admissible tests. The domains of the
two forms matter when recovering their coefficients.

`InvariantSeries k I a` takes an invariant form $I$ on the indicated
submodule of tests, with an expansion

$$I(f)=\sum_\gamma a(\gamma)f_G(\gamma).$$

Here $a$ is extended by zero to the full invariant basis. The support
condition `InvariantSupport` requires finitely many indices over parts
meeting each set bounded by finitely many test supports. For the
elliptic range the nonzero coefficients must also be on admissible
indices in $\Gamma_{\rm ell}$. In the orbital range the statement
works with any support having the indicated discreteness property,
including a discrete support in $\Gamma(G,V,\zeta)$. Existence and
normalization of the invariant expansion, including the central character
projection in (2.6) and the Levi formula in (2.8) for Arthur's forms, are
external. The statement does not construct the invariant trace formula.

`InvariantExtractionStatement` is a separation consequence of these
expansions. Assume normalized regular orbital data, a stable subbasis
and separating multipliers of finite order as in `NormalizedTests`.
In the elliptic range use the Hecke space at a set containing a finite
place. For any set satisfying `InvariantSupport`, a single test in the
required submodule isolates any chosen index in the entire set. In
particular it returns the coefficient when applied to the given form,
provided the set contains its support. The finite-place condition is
used to obtain admissible tests. The orbital assertion requires no such
condition.

`Recovers` expresses the conclusion for a form having at least one such
expansion. There is a unique family of finitely supported coordinates on
the individual stable semisimple parts. It represents the form by the
sum over parts, the nonzero parts are locally finite, and its coordinates
agree with **every** scalar expansion satisfying the hypotheses. Thus
one can supply the invariant input of `CoefficientSystem` directly from
the two invariant forms and the existence of their expansions, without a
choice between competing coefficient sets. This involves no induction
hypothesis on endoscopic or stable coefficients.
