# Regular geometric terms under adelic conjugation

`RegularGeometricAdelicTermStatement` compares the geometric terms of two
rational lifts with conjugate real components and conjugate finite adelic
components. Each lift uses the centralizer Haar transported from the same
regular rational reference in a division algebra. The statement assumes the
quotient point group is locally compact and Polish and fixes its ambient
left-invariant measure.

`regularGeometricCovolume` identifies each rational counting quotient volume
with the reference volume by `transportedCountingCovolume`.
`regularGeometricAdelicTerm` chooses a norm-one real conjugator and a finite
adelic conjugator. The two centralizer transports differ by conjugation by
this pair, by `regularLiftCentralizer_eq_conj` on each factor. The corresponding
map of left quotients carries one orbital measure to the other by compatibility
and uniqueness. Conjugation leaves the real scale of a lift fixed, so the real
and finite tests assemble into the same function on quotient points for both
lifts. The quotient integral and rational covolume therefore agree separately.

`exists_orbitTest_ne_zero_of_isConjAtRealAndFinite` transports a witness that the
test is nonzero somewhere on the orbit. It uses the same norm-one real and
finite adelic conjugation and does not require orbital measures.

The comparison supplies the termwise equality used when grouping rational
orbital terms by ordinary adelic conjugacy, as in Kottwitz, *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. **5** (1992),
equations (19.2)–(19.5), pp. 441–442.
