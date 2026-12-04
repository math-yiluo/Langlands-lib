# The numerical type of the closed fibre of a regular model

Let \(X\) be a regular proper flat model of a smooth proper
geometrically connected curve \(C\) over the fraction field of a
discrete valuation ring. `RegularModelNumericalDataStatement` relates
the scheme-theoretic closed fibre \(Y\) to `NumericalType`.

The `components` equivalence enumerates the irreducible components of
\(Y\). The subscheme \(C_i\) is cut out by the vanishing ideal of its
underlying closed set, so it has the reduced induced structure. The
data assert that the ideal of \(C_i\) in \(X\) is invertible. The
multiplicity \(m_i\) is the length of the local ring of \(Y\) at the
generic point of \(C_i\).

Write \(\kappa_i=\Gamma(C_i,\mathcal O_{C_i})\) and let \(k\) be the
residue field of the base. As \(C_i\) is proper and integral,
\(\kappa_i\) is a finite field extension of \(k\). The number \(w_i\) is
\(\dim_k\kappa_i\). The genus \(g_i\) is measured over \(\kappa_i\)
by the identity \(w_i g_i=\dim_k H^1(C_i,\mathcal O_{C_i})\).
The matrix entry \(a_{ij}\) is the degree over \(k\) of
\(\mathcal O_X(C_j)|_{C_i}\), defined using the dual of the invertible
component ideal. Its diagonal gives the self-intersection numbers.

The proposition asks for the numerical type with these data and its
genus formula at the generic genus. If \(X\) is relatively minimal,
the numerical type is minimal. If \(C\) has a \(K\)-rational point, some
component has both multiplicity and constant-field degree one.
Relative minimality excludes exceptional curves by their contraction
to another regular proper model.

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
The closed-fibre components and their intersection form are in
Situation 9.3 (tag 0C61, p. 36) and Lemmas 9.6–9.7 (tags 0C64 and 0C66,
pp. 36–37). Lemmas 11.2–11.3
(tags 0CA3 and 0CA4, pp. 41–42) and Definition 11.4 (tag 0CA5, p. 42)
give the genus and numerical type. The minimality comparison uses
Lemmas 8.5 and 11.5 (tags 0CD9 and 0CA6, pp. 34 and 42), and
the multiplicity-one assertion uses Lemma 11.7 (tag 0CE8, p. 43).
The contraction and projectivity results are in *Resolution of Surfaces*,
version `ed88ff78`, Lemmas 16.8, 16.9 and 16.11 (tags 0C2M, 0C2N and
0C5P, pp. 49–51).
