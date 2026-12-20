# Values and sections of the associated scheme

Let \(G\) act on \(V\) over \(S\), let \(a:T\to S\), and let \(P\) be
a torsor under \(G_T\). Suppose \(Z\) represents the associated families
for \(P\) and \(V_T\). A point \(p\) of \(P\) over a test identifies
points of \(Z\) with points of \(V_T\) by `Associated.eval`. This is
evaluation of an equivariant family at \(p\).

For \(b:U\to T\) and \(c:U\to S\) with \(ab=c\), `Associated.changed`
uses the canonical comparison of the two pullbacks of \(G\).
`Associated.value` evaluates after this change of group and views the
result as a point of \(V\) over \(S\). `value_comp` gives compatibility
with further tests, and `value_smul` describes a change of frame.

`exists_section` evaluates a point of \(Z\) over \(U\) on the universal
point of the pulled-back torsor. Compatibility with tests and change of
frame make this an equivariant map. Conversely, `exists_point` applies
inverse evaluation to the values of such a map. The resulting class is
constant on pairs of torsor points because they differ by translation.
It therefore descends along the effective epimorphism from the torsor
to \(U\). Both directions keep track of values at every frame.

These are the base change identities needed when testing the extension
condition of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.2.1, p. 40, on a new coefficient algebra.
