# Simple characters on the coarsened lattice chain

`coarseChainCharacter` proves `CoarseChainCharacterStatement`. In the proof of
Bushnell–Kutzko (8.1.5), put \(d=\gcd(m,e(\mathfrak B\mid\mathfrak o_E))>1\),
where \(m\) is the positive character index and \(E=F[\beta]\).
The new chain is \(M_i=L_{id}\), and the new character index is \(m'=m/d\).

The Lean proof coarsens the chain over \(\mathfrak o_E\) and applies `liftChain`
to regard it as a chain over \(\mathfrak o_F\). Both the relative and ambient
periods are divided by \(d\). The normalized valuation comparison gives the
level of \(\beta\) on the new chain, and the normalized critical-exponent
inequality verifies simplicity at \(m'\). The equality of normalized depths
and the inequality \(0\le m'<m\) follow from the period and index formulas.
`exists_exact_definingSequenceChoice` supplies the defining sequence using
`pureStratumSimpleApproximation`.

For each old lattice index \(i\), set \(a=\lfloor i/d\rfloor\).
Then \(ad\le i<(a+1)d\). An endomorphism \(x\) that shifts the new chain by
\(m'+1\) sends \(L_i\) into \(L_{(a+m'+1)d}\), which is contained in
\(L_{i+m+1}\). Applying this to \(x=g-1\) proves
\(U^{m'+1}(\mathfrak A')\le U^{m+1}(\mathfrak A)\).
The new simple-character group \(H^{m'+1}(\beta,\mathfrak A')\) lies in
\(U^{m'+1}(\mathfrak A')\).

The relative periods and indices are divided by the same factor, so the
integer quotients required by transfer agree. The proof obtains transfer from
`simpleCharacterTransferReduction` using `pureStratumSimpleApproximation`,
`simpleStratumGroupProperties`, `simpleCharacterRestrictionTheorem` and
`simpleCharacterChoice`. It takes the transferred character and its equality
with the original character on
\(H^{m+1}(\beta,\mathfrak A)\cap H^{m'+1}(\beta,\mathfrak A')\).

Source is C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via
compact open subgroups*, Annals of Mathematics Studies 129, 1993, (3.6.1)
and the final paragraph of the proof of (8.1.5), printed pp. 274–275
(PDF pp. 286–287), `bushnell-kutzko-1993-admissible-dual-gln`.
