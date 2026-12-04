# Scalar observations after two parameter-dependent centre operations

## Statement

`MovingCenterShiftObservationStatement` concerns a complex Lie algebra \(L\) with enveloping
algebra \(U\) and centre \(Z\), a topological space \(E\), and a family
\(\mu_t : L \to \mathbb C\) (\(t \in E\)) of complex-linear forms vanishing on brackets. Let
\(q_t : Z \to D\) be complex-linear maps into a complex vector space and \(\ell\) a linear
form on \(D\). Assume

- each character evaluation \(t \mapsto \mu_t(X)\), \(X \in L\), is continuous;
- each fixed-input observation \(t \mapsto \ell(q_t(z))\), \(z \in Z\), is continuous.

Then for every \(a \in Z\) the function \(t \mapsto \ell(q_t(\operatorname{shift}_{\mu_t} a))\)
is continuous. The proof uses both continuity hypotheses.

## Proof

The character shift of an enveloping element varies in a finite-dimensional subspace. For a
Lie generator \(X\) the shift adds the scalar \(\mu_t(X)\) to \(X\). Induction over sums and
products gives a finitely generated subspace containing all shifts of any enveloping element.
Intersect it with the centre and choose a basis \(b_i\). Each coordinate functional extends to
a linear form on the centre, so the published fixed-observation lemma
`continuous_centerShift_observation`, which uses the continuity of \(t \mapsto \mu_t(X)\),
makes the coordinates of \(\operatorname{shift}_{\mu_t} a\) continuous in \(t\). Then
\(\ell(q_t(\operatorname{shift}_{\mu_t} a)) = \sum_i c_i(t)\,\ell(q_t(b_i))\), a finite sum of
products of continuous functions, where the second factors are continuous by the
fixed-observation hypothesis on \(q\).

## Source

This continuity supports a derived archimedean centre-operator argument for the generic
separation step in Lapid's Proposition 5 (*On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Clay Math. Proc. 13, 2011, §6, printed p. 323) and its Levi
application in §7, printed p. 324: there a character shift precedes the transfer to another
Levi and its shifted finite quotient.
