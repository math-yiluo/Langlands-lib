# Proof of the gamma quotient for one mixed summand

`Langlands.Endoscopy.CoTempered.mixedCross` proves
[`MixedCrossStatement`](MixedCross.md), the analytic calculation used for the smaller
parameter in Lemma 7.6.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3 (printed
pp. 94–97 and 135), through Corollary 4.5.3. The notation is that of the statement page:
$X$ is a family of $m+1$ A-representations, $P$ its first $m$ terms, $T$ the last term,
$A=X_k$ the mixed term, $c$ the conjugation given by the lift (trivial when there is no
lift), $\widehat B$ the interchange of the two $\mathrm{SL}_2$ factors, $B^A$ the Arthur
inflation of the diagonal restriction and $\gamma(B,C)$ the normalized gamma factor of the
tensor product of the associated L-representations. Write $e(Y)$ for the signs `sign`.

The argument has three parts. The ratio in the conclusion is the inverse of the factor of
$D_X$ at the index of $T$. That factor is $D_X/D_P$. The two continued values in the
hypotheses then give the continued value of the ratio. In the quadratic case a separate
computation identifies the signed cross product with the same function near zero.
Every identity between gamma quotients below holds at each $z$, including the points where
a gamma factor vanishes, under Lean's convention $a/0=0$. Cancellation of the two
transitions happens only on a punctured neighbourhood of zero, where the relevant
analytic extension does not vanish. No value of a gamma factor at the origin is used.

## The ratio inverts one factor of the transition

`crossFactor` is the factor of `transition` at the index of $T$:

$$
q(z)=\frac{\gamma(\widehat T,c\widehat A)(z)}{\gamma(\widehat T,cA^A)(z)} .
$$

`ratio_eq_inv` shows that `ratio` equals $q(z)^{-1}$ at every $z$. Without a lift, $c$ is
the identity, `ratio` is $\gamma(\widehat T,A^A)/\gamma(\widehat T,\widehat A)$ and $q$ is the
same quotient inverted, so this is $(a/b)^{-1}=b/a$.

With a lift $s$, the conjugated GL term stands first in `ratio` and the conjugation sits on
$T$. In $q$ the conjugation sits on $A$ and $T$ stands first. Three facts identify them.

1. `gamma_div`: if $B$ and $B'$ have the same infinitesimal parameter (`artinLambda` of the
   associated L-representations), then for every $C$,
   $\gamma(C,B)/\gamma(C,B')$ is the quotient of the corresponding `monodromyFactor`s. This is
   `normalizedGamma_div` with intertwiner $1$. The tensor products have the same
   infinitesimal parameter, so the epsilon value of the underlying Weil representation, a
   nonzero number, cancels. It applies to the pairs $(A^A,\widehat A)$ and
   $(cA^A,c\widehat A)$: a diagonal restriction and an interchange of the two
   $\mathrm{SL}_2$ factors agree on the diagonal of $\mathrm{SL}_2\times\mathrm{SL}_2$, so
   the equality of infinitesimal parameters holds by definition.
2. `associatedArtinRep_conjugateA`: conjugating an A-representation in the Weil variable
   and then inserting the Artin norm gives the conjugate (`conjugateL`) of its associated
   L-representation. The Arthur coordinate uses the diagonal of the Artin norm, which is
   invariant under the action of the lift (`diagonal_action`).
3. `monodromyFactor_tensor_comm` exchanges the tensor factors. `conjugateTensorFactor_comm`
   says that the monodromy factors of $\varphi\otimes c\chi$ and $\chi\otimes c\varphi$ agree.

Writing $M$ for the monodromy factor of a tensor product of associated L-representations,
these give, at every $z$,

$$
\text{ratio}=\frac{M(c\widehat T\otimes A^A)}{M(c\widehat T\otimes\widehat A)}
=\frac{M(A^A\otimes c\widehat T)}{M(\widehat A\otimes c\widehat T)}
=\frac{M(\widehat T\otimes cA^A)}{M(\widehat T\otimes c\widehat A)}=q^{-1}.
$$

## The two transitions differ by that factor

`transition_split` shows $D_X(z)=D_P(z)\,q(z)$ at every $z$. In `transition`, the product
over $i\neq k$ in $\mathrm{Fin}(m+1)$ is written as a filtered product over all indices and
split by `Fin.prod_univ_castSucc` into the indices of $P$ and the last index. The indices
$i\ne k$ of $P$ give $D_P$. The last index differs from $k$ and gives $q$.

## The first conclusion

By hypothesis there are functions $g_1,g_2$ analytic at $0$ with $D_X=g_1$ and $D_P=g_2$
on a punctured neighbourhood of $0$, and $g_1(0)=e(X)/\beta$ and $g_2(0)=e(P)/\beta_+$.
The signs are powers of $-1$ and $\beta,\beta_+\neq0$, so both values are nonzero.
Continuity gives $g_2\neq0$ on a punctured neighbourhood. There, with $D_P(z)\neq0$,

$$
q(z)^{-1}=\frac{D_P(z)}{D_P(z)\,q(z)}=\frac{g_2(z)}{g_1(z)} .
$$

This also holds when $q(z)=0$, where both sides are $0$. Hence
$e(X)/(e(P)e(\{T\}))\cdot\text{ratio}$ agrees near $0$ with
$e(X)/(e(P)e(\{T\}))\cdot g_2/g_1$. That function is analytic at $0$ because $g_1(0)\neq0$.
Its value is

$$
\frac{e(X)}{e(P)e(\{T\})}\cdot\frac{e(P)/\beta_+}{e(X)/\beta}=\frac{\beta}{\beta_+e(\{T\})} .
$$

This part uses neither the parity hypothesis nor temperedness. The hypothesis on the base
field case (`lift = none → E = baseExtension F`) is not used.

## The signed cross product

Let the lift be $s$ and split the classes by `finSumFinEquiv` into $P$ and $\{T\}$.

- `sign_split`: for families of common parity the multisets of infinitesimal classes are
  stable under conjugate duality. `infinitesimalPairs_split`, through
  `DualPairs.pairCount_union`, then gives $r(X)=r(P)+r(\{T\})+|\mathrm{pairOverlap}|$.
  Hence $(-1)^{|\mathrm{pairOverlap}|}=e(X)/(e(P)e(\{T\}))$.
- `signedCrossProduct_apply`: since the second part has the single index $T$, the signed
  cross product is $(-1)^{|\mathrm{pairOverlap}|}\prod_{i<m}$ `pairRatio`$(X_i,T)$. The
  class quotients `classRatio` of the representatives are these `pairRatio`s by definition.
- For $i\neq k$, both $X_i$ and $T$ are tempered. `pairRatio_tempered` gives
  `pairRatio`$(X_i,T)=1$ on a punctured neighbourhood: for tempered parameters the diagonal
  restriction is the interchange (`diagonalA_eq_swap`), and normalized gamma factors do not
  vanish on a punctured neighbourhood.
- `pairRatio_eq_ratio`: for tempered $T$, `pairRatio`$(A,T)$ equals `ratio` at every $z$.
  `pairRatio_eq` writes it as $M(A^A\otimes cT^A)/M(\widehat A\otimes c\widehat T)$, and
  $T^A=\widehat T$ by `diagonalA_eq_swap`. The other side is rewritten by `gamma_div`,
  `associatedArtinRep_conjugateA` and `monodromyFactor_tensor_comm` as in the first part.

`signedCrossProduct_eventuallyEq` combines the last three points. On a punctured
neighbourhood of zero, the signed cross product equals $(-1)^{|\mathrm{pairOverlap}|}$ times
`ratio`. By
`sign_split` this is the function of the first conclusion. Its analytic extension therefore
also extends the signed cross product, with the same value $\beta/(\beta_+e(\{T\}))$.
