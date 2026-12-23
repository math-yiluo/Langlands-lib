# Constructing local character rows from standard modules

Arthur, *The endoscopic classification of representations*, §3.5,
pp. 154–158, passes from the standard characters to (3.5.6) and then
writes (3.5.7) in terms of elliptic Levi data. `StandardRowsStatement`
performs the corresponding change of indices and coefficients for each
irreducible character separately.

`LocalFamily.Expansion.Standards` specifies the inverse Langlands
transition. For each irreducible index $l$, the finite integral row
$n(l,a)$ expresses its trace as a sum of standard traces on the same
ambient group. The leading coefficient is one. Other nonzero terms
have smaller exponent norm. A class label is constant on the row.
Each standard index $a$ specifies an `InducingBlock` and an irreducible
label of its finite central cover.

`Standards.Descent` specifies the elliptic Levi data. For each essential
lift $r$ of the block at $a$, `Emb a r` indexes a finite set of
placements in the ambient group. `constantTerm` is the assumed descent
identity for that one lifted character, as a sum of lifted traces on
descended tests with positive weights $\gamma$. This accommodates the
adjustments for multiple embeddings on p. 158. The orbit of each
placement retains the exponent norm and the class label. Each class
contains finitely many orbits. The dimension of the elliptic Levi is
at least that of the inducing Levi, with equality precisely when the
chosen representative is the identity. In this case the orbit has
trivial R-group element. A placement of the identity lift is specified
for each standard index.

The construction uses one occurrence for each $(a,r,e)$ with
$n(l,a)\ne0$, $r$ essential and $e\in\mathrm{Emb}(a,r)$. Separate
occurrences can give the same orbit. With the sign and representative
information `Leading`, the definitions `rows`, `model` and
`presentation` produce the two local row descriptions with identical
labels. The coefficient before the placement weight is
\[
 n(l,a)\,|E_a|^{-1}\operatorname{tr}\xi_a(\mathrm{pick}_a(r)),
\]
where $E_a$ is the central cover and $\xi_a$ the standard label.
The normalization counts all essential elements of the cover as in
`StandardFourierStatement`.

Given that Fourier statement and `RGroup.TraceStatement`, the conclusion
supplies `Leading`, the formula on arbitrary individual tests, and
`FiniteClasses` for these rows. The Langlands transition and the
descent identity are inputs to this construction.
