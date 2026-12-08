# Weyl integration for a determinant-twisted trace

`KappaWeylIntegrationStatement` gives an absolutely convergent Weyl expansion
of the twisted trace of a Schwartz–Bruhat function on \(\mathrm{GL}_n(F)\).
It takes a locally integrable character density that is locally constant on
the regular semisimple locus. The torus Haar measures can be prescribed.
The formula uses compatible quotient measures which are independent of the
test function. Each torus integrand is zero off the regular locus. On that
locus it is the product of the Weyl weight, the character value and the
determinant-weighted orbital integral.

`kappaWeylIntegration` applies ordinary Weyl integration to the product of
the test function and the character density. At a regular point \(g\),
covariance gives
\(\Theta(x^{-1}gx)=\kappa(\det x)\Theta(g)\). When the determinant character
is trivial on the centralizer, this equality rewrites the orbital integral
of the product as the character value times the weighted orbital integral.
Otherwise the centralizer forces the character value to vanish, so both
integrals of the product on that orbit and the weighted contribution vanish.
The torus integrability and absolute summability follow from the ordinary
formula under the same compatible measures.

The weighted orbital integral and its centralizer condition are those of
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)* (1995), §3.4, p. 140. Their §3.9, p. 143, supplies the
regular-locus character context. The Weyl integration step follows the
ordinary character argument in Clozel, *The fundamental lemma for stable
base change* (1990), §2.1, proof of Proposition 2.1, pp. 261–262, with
determinant-character covariance accounting for the orbit weight.
