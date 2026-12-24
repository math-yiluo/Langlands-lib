# Surjectivity of evaluation on the global rigid band

`ThetaSurjectivityStatement` formulates the surjectivity in T. Kaletha,
*Global rigid inner forms* (2018), §3.3, (3.10) and the paragraph
following it (p. 29), which invokes Corollary 3.2.9.

Let $F$ be a number field, $\Gamma$ its absolute Galois group, and
fix lifts of places with an admissible exhaustive tower. Suppose the
profinite global extension $E$ with band $P$ has the distinguished
finite projections of its class, as specified by `BandH2.FiniteCondition`.
For every finite abelian group $A$ with continuous $\Gamma$-action
for the discrete topology, the assertion is that
$$
\operatorname{Hom}_{\Gamma,\mathrm{cont}}(P,A)\longrightarrow H^2(\Gamma,A),
\qquad \phi\longmapsto \phi_*[E]
$$
is surjective.

Here $A$ denotes the geometric **point group** of a finite group of
multiplicative type, in contrast to the character group in the finite
Tate calculation. In characteristic zero the geometric description uses
finite abelian Galois modules. The action hypothesis says each orbit
map is locally constant. The domain uses `InvariantHom` with the full
subgroup of $A$, and the codomain uses normalized locally constant
two-cocycles modulo locally constant coboundaries. The definition of
`transgression` evaluates the extension class. Every band homomorphism
factors through a finite level, so the evaluation only needs the finite
condition, as in `transgression_eq_of_finiteImages`. The adelic condition
of Proposition 3.5.2 is unnecessary for this assertion.
