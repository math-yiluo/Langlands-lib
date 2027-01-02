# Generic intertwining on the archimedean diagonal Levi

`ClassicalForm.DiagonalWhittaker` states the conjunction of the real
and complex complete linear flag specializations of AGIKMS v3,
Theorem 1.8.1, p. 27. The normalization comes from §1.7, pp. 24–25.
The split parameter is tracked in the smooth model of normalized
induction. This module states the result.

Fix \(K=\mathbb R\) or \(\mathbb C\), a real additive parameter
\(a\ne0\), a permutation \(p\) of \(n\) entries, and an irreducible
unitary Hilbert representation \(\pi\) of the full diagonal Levi of
\(\mathrm{GL}_n(K)\). The diagonal Levi is abelian and has trivial
unipotent radical in its Borel, so its inducing form may be any
nonzero continuous linear form. The hypothesis `FlagPair.Returns`
uses the signed Tits lift \(w\) of \(p\). It admits ordinary equivalence
or equivalence under the twisted action, with the inverse twist of the
specified involutive real algebra automorphism. These give the linear
cases of the two parts of the theorem. The complex field uses the
trace additive character.

The statement requires a presentation of the full action by individual
field characters to exist. For **every** presentation \((\delta_i)_i\),
let \(t\) be `entryParameter` of its radial exponents. The normalized
field absolute value is used, with real dimension two over the complex
field. There is a unique operator \(A\) satisfying both conditions below.

* `LinearDirections.EntryValue` fixes the target volume in the
  self-dual entry frame and the multiplier
  \[
      \prod_{i<j,\ p(j)<p(i)}
        \gamma_A(u_i-u_j,\delta_i\delta_j^{-1},\psi_a),
      \qquad u=\operatorname{entryCoordinates}(z-t).
  \]
  There must exist integral data with exactly this measure and scalar.
  Every matching set of integral data has \(A\) as its unique regular
  value at \(t\). Matching allows compensating positive changes of
  measure and equality of the resulting scalars on a nonempty open set.
* `FlagPair.UpperEquation` requires existence of upper Haar measure
  and a norm-one inducing form. For every upper Haar measure and
  nonzero continuous inducing form there must exist entire, everywhere
  nonvanishing source and target Jacquet families. For any entire
  continuations with this measure and form it requires
  \[
      \Omega_w(wt)\circ A=\Omega(t).
  \]
  The two families use the same upper cell, signed longest lift and
  positive sum of simple coordinates. Their inducing actions are the
  restriction of \(\pi\) to the zero Levi and its transport by \(w\).
  No additional pairing is composed with \(A\) in this equation.

The statement is confined to the diagonal Levi. Its regularity and
existence clauses spell out the operators and functionals used in the
source equation.
