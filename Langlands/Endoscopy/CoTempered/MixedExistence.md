# Existence of the twisted terminal scalar

The argument of AGIKMS, Proposition 4.5.2, printed pp. 94–95, uses a twisted Aubert action on an ordinary irreducible image. Here `OrdinaryImage X W hW` asks that the ordinary alternating operator on the finite-length class of the input of `X` give either the class of the irreducible representation $W$ or its negative. The sign in this hypothesis concerns the ordinary Grothendieck group. It does not prescribe the scalar of a twisted intertwiner.

For a supporting shape $B$, set $m=B.\mathrm{length}-1$. By `signed_class` the class of the actual degree-$m$ terminal quotient is the ordinary alternating image multiplied by $(-1)^{n-B.\mathrm{length}}$. Under `OrdinaryImage` this is $[W]$ up to sign. An actual object cannot have class $-[W]$, and equality with $[W]$ gives a representation isomorphism to $W$. This proves `last_equiv`. Irreducibility of the input and positive rank provide a support witness in `exists_terminalComparison`.

For `op_surjective`, reversal permutes the cut sets of any fixed cardinality. The inverse unsigned map at each cut, applied after rescaling by the inverse nonzero orientation sign, gives a preimage upon reindexing by this permutation. Thus the action on each degree is surjective.

Compose the projection to the terminal quotient with the isomorphism to $W$, giving a resolution map $q$. Let $T_m$ be the action on the degree and $L$ its signed descent, so that $Lq=(-1)^m qT_m$. If $A$ is an invertible operator on $W$ twisting by the same automorphism, $A^{-1}L$ is an ordinary intertwiner. Schur's lemma applies since the irreducible target is admissible by finite length. Thus $L=\beta A$, giving

$$q T_m v = ((-1)^m\beta) A(qv).$$

The surjectivity of $qT_m$ forces $\beta\ne0$, and a lift of a nonzero vector gives `Detects`. This is `Resolves.exists_detects`. Conversely `Resolves.signedOp_eq_of_detects` obtains the signed descent formula from a single detecting lift by `op_signed`. The GL conclusion `exists_terminalComparison` supplies a nonzero scalar without specifying its value or identifying which parameter realizes the ordinary image.
