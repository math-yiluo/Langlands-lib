# The terminal quotient of a binary normalized product

`terminalProduct` proves `TerminalProductStatement`, the positive-rank binary
case of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv 2410.13504v3, Theorem B.2.3(5), p. 159. Write
$H_d$ for degree $d$ of the matrix cut complex modulo the incoming image.
For the two finite-length factors with the given quasicuspidal support
presentations, set $i=\ell(S)-1$ and $j=\ell(T)-1$. The proof constructs an
ordinary representation equivalence
\[
H_{i+j+1}(A\times B) \simeq H_j(B)\times H_i(A),
\]
where the products are normalized and the right side is transported from
rank $b+a$ to rank $a+b$ by `generalLinearRankCast`.

The two presentations give `SupportAt` in degrees $i,j$. Their concentration
bounds give $i+1\le a$ and $j+1\le b$. The product has finite length, and
`SupportAt.productHomology` gives homology concentration at $i+j+1$. The
extra cut separates the two block lists. The concentration proof combines
exactness below this degree with vanishing of the higher terms by finite
length induction in each factor.

The key map is the surjection `GL.binaryTerminalQuotient`. Its two rational
hypotheses follow from `rationalAubertExact` and the application of
`rationalAubertOppositeInductionStatement_of_jacquet` to
`rationalAubertFunctorJacquet`. The latter implication uses self-adjunction
of the rational Aubert functor. The construction proceeds as follows.

1. `binaryAmbientTerminal` carries the quotient and concentration to the
   rational standard induction model. The ambient root count $a+b-1$ exceeds
   the Levi count $(a-1)+(b-1)$ by one, so degree $i+j+1$ in the ambient
   complex and degree $i+j$ in the Levi complex correspond to the same rank.
2. `rationalTerminalInduction` identifies the ambient quotient with opposite
   induction of the Levi quotient. On the Levi, splitting the cuts into the two
   blocks gives `binaryLeviTerminalMap`, a surjection to the tensor of the
   matrix terminal quotients in degrees $i,j$.
3. `binaryOpposite_surjective` lifts this surjection through opposite induction.
   Exchanging the coordinate blocks via `oppositeBinaryEquiv` puts the resulting
   product in upper parabolic form with the two factors reversed.

The surjection exhibits the right side as a subquotient of the left side.
`SupportAt.oppositeEquiv` combines this inclusion with equality of the two
finite-length Grothendieck classes. A subquotient of the same length as the
whole representation is isomorphic to it. This last step retains the extension
information for reducible representations.
