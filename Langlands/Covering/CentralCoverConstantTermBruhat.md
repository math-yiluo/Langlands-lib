# Bruhat unfolding of covering constant terms

Let \(F\) be a number field and \(G\) an affine group scheme locally of finite
type over \(F\). Let \(p:P\to G\) and \(q:Q\to G\) be the source and target
morphisms. The affine geometric unipotent radical \(V\to Q\) maps to \(G\)
by a closed immersion. Write the rational and adelic point groups as their
images in \(G(\mathbb A_F)\). Fix a finite central topological covering
with a rational splitting and a continuous homomorphic lift of
\(V(\mathbb A_F)\) that agrees with the rational splitting on their intersection.
`coverConstantTermBruhat` computes the constant term of the rational
sum of a continuous function \(\Phi\) invariant under the lifted
rational points of \(P\). The hypotheses give a finite set of rational
Bruhat representatives \(w_i\), the corresponding outer rational
subgroups \((Q(F)\cap w_iP(F)w_i^{-1})V(F)\), and a uniform bound for the sum of absolute values over
the lifted \(V(\mathbb A_F)\)-orbit of the given argument.

The constant term is the sum over the Bruhat representatives and
outer rational cosets of integrals over
\((V(F)\cap w_iP(F)w_i^{-1})\backslash V(\mathbb A_F)\).
Each norm integral is finite and each outer series is summable.
The quotient measure comes from Haar measure on \(V(\mathbb A_F)\)
normalized using \(V(F)\backslash V(\mathbb A_F)\). The integrand
evaluates \(\Phi\) through the chosen rational and unipotent lifts.

The proof fixes the covering argument \(e\) and extends
\((a,n)\mapsto \Phi(\sigma(a)j_V(n)e)\) to a measurable function on
the base group. It preserves left \(P(F)\)-invariance. Applying the
base Bruhat unfolding at the identity gives the integrals on the
stabilizer quotients. For an outer rational representative \(y\),
rewrite \(w_i^{-1}n y\) as \((w_i^{-1}y)(y^{-1}n y)\).
The lifts commute with conjugation by \(\sigma(y)\), so the integrand
of the measurable extension agrees with the lifted integrand at
\(\sigma(y)e\). The evaluation formula of the measurable extension
also identifies the two constant terms before unfolding.

This is the Bruhat unfolding step of Bernstein–Lapid, *On the
meromorphic continuation of Eisenstein series*, §6.10, p. 208,
in the proof of (6.17).
