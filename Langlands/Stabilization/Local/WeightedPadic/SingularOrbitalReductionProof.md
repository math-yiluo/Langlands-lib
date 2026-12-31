# Proof of the singular orbital criterion

`singularOrbitalReduction` proves `SingularOrbitalReductionStatement`.
The proof uses all four hypotheses. The Lie algebra argument works with
algebraic linear forms on Schwartz–Bruhat tests. The last step uses the
actual measure on a quotient of the group.

## Covariance and the cone

For an `AdjointDescent.Datum` write \(V\) for the derived algebra and
\(N\) for its cone. Identify two tests if they have equal evaluations by
all covariant distributions. Suppose every covariant distribution supported
on \(N\) kills a test \(f\). Then \(f\) is equivalent to a test vanishing
on \(N\). Indeed, the tests admitting such representatives form a subspace.
If it did not contain \(f\), a separating linear form would be nonzero on
\(f\) and vanish on that subspace. It would be supported on \(N\) since the
subspace includes every test vanishing there. It would also be covariant
since the subspace contains every pullback difference
\(h\circ\operatorname{Ad}(g)-\chi(g)h\). This contradicts the hypothesis.
This is `offConeRep`.

Dilation \(D_s f(v)=f(s^{-1}v)\) respects the equivalence, since it commutes
with conjugation. It preserves the regular kernel as precomposition of a
regular form with \(D_s\) simply changes its supporting orbit's scalar
from \(a\) to \(s^{-1}a\). Thus the successive differences \(D_s-c\) also
preserve that kernel.

Suppose \(s^n\to0\), \(D_s f\) is equivalent to \(c f\) with \(c\ne0\), and
all covariant distributions supported on \(N\) kill \(f\). Choose an equivalent
representative \(k\) vanishing on \(N\). Every point of its support is separated
from zero by a continuous invariant on the ambient Lie algebra by definition
of the cone. Pull back clopen sets in the field and use compactness to cover
the support by a finite union \(U\) of invariant clopen sets avoiding zero.
Multiplication by \(1_U\) preserves equivalence by covariance. The tube lemma
applied to scalar multiplication at zero and the compact support of \(k\)
gives an \(n\) with \(1_U D_{s^n}k=0\). This test is equivalent to
\(c^n k\), so every covariant distribution kills \(k\) and hence \(f\).
This proves `eigenLocal`.

## Fourier transform and the roots

The Killing form on \(V\) is nondegenerate by reductivity in characteristic
zero and is preserved by each Lie automorphism. For a linear isometry \(e\),
identifying \(V\) with its dual by the pairing gives the identity as the
composition of the dual of \(e\) with the transport of \(e\) to the dual.
Taking determinants gives \((\det e)^2=1\), so the Haar modulus is one.
Changing variables now shows that Fourier transform \(L\) for the Killing
form commutes with each adjoint pullback. The proof of `fourierData` uses
`pairingFourierSB_scalarDilation` and double Fourier inversion for a
self-dual bicharacter. With any additive Haar normalization it obtains
\[
 L D_s=\delta(s)D_{s^{-1}}L,\qquad L^2=k D_{-1},\qquad k\ne0,
\]
where \(\delta(s)\) is the Haar modulus of scalar multiplication on \(V\).

In positive dimension take the contraction and list of roots furnished by
`AdjointNullHomogeneityStatement`. If \(D_s f\) is equivalent to \(c f\) for a
listed root, then \(D_s L f\) is equivalent to \((\delta(s)/c)Lf\). No listed
root \(a\) can equal this new value, since both \(|a|^2\) and \(|c|^2\) are
strictly greater than \(\delta(s)>0\). On this new eigenclass each successive
difference acts by the nonzero scalar \(\delta(s)/c-a\). The homogeneity
hypothesis therefore forces every covariant form supported on the cone to
kill \(Lf\). Applying `eigenLocal` gives vanishing for every covariant form.
Precomposing with \(L\) and reflection and using inversion gives vanishing on
\(f\) itself. This proves `noEigen`.

## Induction and the twisted orbit

Induct on the dimension of \(V\). In dimension zero `AdjointOffNullStatement`
gives density directly. In positive dimension apply all the differences to
a regular-kernel test. Homogeneity and `offConeRep` give an equivalent test
vanishing on the cone. It still belongs to the regular kernel, so the
off-cone hypothesis and the induction hypothesis give vanishing for all
covariant forms. Remove the differences by induction on the list. Once
\((D_s-c)f\) is equivalent to zero, `noEigen` gives the same for \(f\).
This proves `AdjointDescent.Datum.density` under the two adjoint hypotheses.

For the given twisted point choose the subgroup and compatible measure
provided by `TwistedOrbitMassStatement`. The character is trivial on this
subgroup. The weighted restriction of a test is continuous by descent to
the quotient, bounded by unitarity and compactness of the test support, and
supported over that compact set. Its integral converges by the mass bound.
Integrating the linear restrictions gives a distribution supported on the
twisted orbit. The pullback at \(g\) evaluates the test after twisted
conjugation by \(g^{-1}\) in the orbit convention. Right translation on the
quotient by \(g^{-1}\) preserves its measure, and the character contributes
exactly the factor \(\omega(g)\).

`TwistedRegularSliceStatement` factors this distribution through a Lie test
map and a covariant distribution supported on the cone. For a test in the
group kernel, apply the regular comparison to the singleton containing that
test. Every regular form then kills the Lie test, since the corresponding
normalized group row vanishes. Adjoint density gives zero for the factored
distribution and hence for the original convergent orbital integral.
