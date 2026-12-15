# Pointwise density for the Harris norm-one coefficient

`harrisNormOneCoefficientDensity` proves `HarrisNormOneCoefficientDensityStatement`
by applying `harrisNormOneCoefficientDensity_of_orbitalVanishing` to
`harrisNormOneCoefficientOrbitalVanishing` for the same `D` and `C`.

Fix the Haar measure $\mu$ on $G_1=\{|\nu|=1\}$, a regular semisimple
$\gamma$ and the supplied orbital measures. In the index set
`Option {f : TestFunction σ χ // IsCentrallyCovariant D f}`, `none` picks
out $b(g)=d\langle x,P_0(g^{-1})x\rangle$ and `some f` picks out the
restriction of $f$ to $G_1$. Write $h_i$ for the resulting functions.
The vector of orbital integrals of the $h_i$ at `normalized σ γ` lies
in the closure, for the product topology, of the complex span of the vectors
$$
\left(\int_{G_1}h_i(g)\Theta(g)\,d\mu(g)\right)_i
$$
for regular character functions of tempered representations of central
character $\chi^{-1}$.

The reduction tests this closure using `mem_closure_span_of_forall_finsupp`.
A finitely supported linear relation on all character vectors splits into
a scalar at `none` and finitely many weights at `some f`. Orbital vanishing
says precisely that these same weights give a relation on the orbital
vector. Thus the coefficient and all compact tests occur in a single
pointwise closure.

This is the finite-coordinate consequence of the separation principle in
James Arthur, *Harmonic analysis of invariant distributions* (1978),
Example on printed p. 384 and Corollary (a) of Theorem 2 on printed p. 388.
The inclusion of the coefficient alongside the compact tests serves the
replacement of a pseudo-coefficient by a matrix coefficient in the regular
case of Robert Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties* (1992), proof of Lemma 3.1, printed p. 659.
