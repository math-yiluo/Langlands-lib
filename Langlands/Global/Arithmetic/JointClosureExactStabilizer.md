# Exact Weil stabilizer over a joint Galois closure

Let \(F\) be a \(p\)-adic field and let \(F'\) and \(T\) be finite extensions
in its common algebraic closure. The module defines `compositum F F' T` as
the join of the two intermediate fields and `jointClosure F F' T` as the
Galois closure \(M'\) of that compositum over \(F\).
`HasExactWeilStabilizerOver F F' T χ` requires that the stabilizer in
\(W_F\) of the restriction of \(\chi\) to \(W_{M'}\) be exactly \(W_{F'}\).
The action of \(g\) on the restricted character is precomposition by
\(x\mapsto g^{-1}xg\). This is a variant of Harris's condition (4.12) in the
proof of Lemma 4.7, p. 204 (`harris-1998-local-langlands`), which uses the
Galois closure \(\widetilde F\) of \(F'\).

`HasExactWeilStabilizerOver.hasExactWeilStabilizer` recovers (4.12).
The inclusion \(\widetilde F\subseteq M'\) gives the reverse inclusion of
Weil subgroups. Conjugation on both subgroups is computed in \(W_F\), so
an element stabilizing the character on \(W_{\widetilde F}\) also
stabilizes it on \(W_{M'}\) and belongs to \(W_{F'}\). Conversely, any
element of \(W_{F'}\) stabilizes restrictions of its characters to normal
subgroups by invariance under inner conjugation.

`hasExactWeilStabilizerOver_of_unitNorm` transports the unit-norm
stabilizer over \(M'\) through the norm and conjugation squares of a
normalized reciprocity family. Surjectivity of reciprocity on \(M'^\times\)
turns stability on \(W_{M'}\) into invariance of the pulled-back character
on field units. The exact unit-norm stabilizer then says that the
corresponding automorphism of \(M'\) fixes \(F'\).

`exists_exactWeilStabilizerOver_of_unitAgreement` applies
`auxiliaryCharacterFirstOrder` to the copy of \(F'\) in \(M'\) and pulls
its character back to \(F'^\times\) by the isomorphism on units. Norms
from \(M'\) preserve spectral norm one because each conjugate has the
same spectral norm. Agreement on norm-one elements of \(F'^\times\)
therefore preserves the exact unit-norm stabilizer of the chosen
character. The reciprocity transport gives the stated Weil stabilizer
for every normalized reciprocity family. This extends the construction
in `HenniartHarrisDatumExactStabilizerProof` by applying its local
argument to \(M'\).
