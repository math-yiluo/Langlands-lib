# Virtual traces and inducing families

`TraceOrbitsStatement` formulates the part of twisted Paley–Wiener needed
on a rational Levi. The sources are Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §§2.9–2.11, pp. 42–46, and §§6.1–6.2,
pp. 128–130. Use the rational origin convention of §2.6, p. 38.
This is an existence statement about a collection of inducing families
with specified properties. It does not classify the collections.

## Space of virtual classes

For a twisted rational space \(M\) with admissible character and a full
lattice realization \(e\) of the twisted height, `traceSpan M e` is
the complex span of the twisted distributions
\(\operatorname{tr}(\tau_s(\cdot))\), with \(\tau\) ranging over
`TemperedOmega M` and \(s\) over the imaginary torus. Linear relations
are imposed by equality on compact tests. In particular a representation
with zero twisted trace has zero class, and a scalar multiple of the
twisted operator gives the corresponding multiple of the trace vector.
At level \(H\), `withoutFixed e H` is the span of the generators for
which the underlying representation has no \(H\)-fixed vectors.
Unramified twists are trivial on \(H\).

## Realizing an orbit

`OrbitSource` requires a rational inducing Levi \(N\) of \(M\), an
admissible character on it, a normalized parabolic chart \(Q\), and
coordinates \(d\) identifying its height lattice with the lattice of
the orbit. The orbit's \(q\) is the linear projection of heights. Its
pullback \(q^*\) is dual for `phase`. With \(z\) the image of the Levi
origin and \(q(y)=e(H_M(z))\), the orbit vector at \(\nu\) must be the
distribution
\[
 \operatorname{phase}(y,\nu)\,
 \sum_i c_i\operatorname{tr}\left(
     \operatorname{Ind}_{\tilde Q}^{\tilde M}(\tau_{i,\nu})(\cdot)\right).
\]
The finite sum uses the actual induced actions of `TwistedInduction`,
with Haar measure `M.D.dg`. Iwasawa decomposition permits lifting the
height of \(z\) since the compact subgroup and the radical have zero
ambient height. The monomial accounts for the two choices of origin.
Under \(\nu\mapsto\nu+q^*s\) the origin operator acquires the factor
\(\operatorname{phase}(-e(H_M(z)),s)\) in addition to the ordinary
twist. The monomial acquires its inverse. Thus the statement gives
\[
 T_s O(\nu)=O(\nu+q^*s)
\]
for every orbit with such a source. Here \(T_s\) is the unique linear
action sending the trace vector at \(t\) to that at \(t+s\). Its
well-definedness follows by multiplying the test by the height character.

## Existence and the image theorem

The first conclusion gives `TraceOrbits` with the following properties.

* The orbit vectors span the virtual trace space.
* For every \(H\), outside a finite list of orbits all vectors of an
  orbit belong to `withoutFixed e H`.
* For each \(H\) one compact open \(U\) works for every linear form
  vanishing on `withoutFixed e H` and polynomial on each orbit. Such
  a form is evaluation on a compact smooth \(U\)-biinvariant test.
  Polynomial means a finite sum of phases with exponents in the
  inducing lattice. The finite list condition already forces finite
  support in the orbit index for these forms.

The intended realization takes representatives of the imaginary orbits
of elliptic inducing data, allowing the scalar ambiguity in choosing a
twisted operator. The trace decomposition of §2.9 and induction of
§§2.10–2.11 account for the spanning condition. At a fixed level only
finitely many inducing orbits contribute, as in the finiteness used in
§6.2. This is the finite-level assertion on the inducing representations
before choosing a linear form. In the second form of Paley–Wiener the
Weyl and scalar relations are automatic for a linear form on these
distributions. The finite phase condition is unchanged by multiplying
by the monomial above. The image and common level then correspond to
§6.2 and the complement of §6.1. The ordinary coordinate convention
for biinvariance can be obtained by shrinking the subgroup to take the
right twist into account.
