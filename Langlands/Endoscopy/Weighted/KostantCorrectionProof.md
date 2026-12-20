# Weyl transition and descent for normalized Kostant lifts

`Langlands.Endoscopy.Weighted.kostantCorrection` proves
[`KostantCorrectionStatement`](KostantCorrection.md). The proof uses the
right action on Cartan points and the order of the pinned representatives
specified there. All the constructions take place over the given field
under `Ngo.GoodCharacteristic`.

Let $z$ have toral vector $H$ and let $Y$ be the given Kostant value.
Choose a normalized lift $C$ from $H$ to $Y$ by
[`kostantBigCell`](KostantBigCellProof.md). For each Weyl element $w$,
[`reduced_exists`](KostantCorrectionWords.md) gives a reduced expression.
Write $m_z(w,L)$ for `r.correction z w L`.

## Induction on a reduced expression

For **every** reduced expression $L$ of $w$, `normalized_word` constructs
a regular Cartan point $z'$ with coordinates $z.x\circ w$ for which
$C m_z(w,L)$ is a normalized lift to $Y$. At the empty word the inversion
set is empty by `roots_one`, so the correction is the identity.

Suppose the expression is extended on the right by a simple reflection
$s_a$. By `reduced_snoc` the prefix is reduced and $w(a)$ is positive,
where $w$ denotes the prefix product. Apply the induction hypothesis to
the prefix. Since $C m_z(w,L)$ carries the vector of $z'$ to $Y$, the
original characteristic map takes the same value on both vectors by
`IsCharacteristicMap.adjoint_eq`. Thus `value_of_lift` recovers the
Kostant value hypothesis at $z'$.

With $t=z'.\mathrm{value}(a)$, the
[simple transition](KostantCorrectionSimple.md) now gives a normalized
lift
$$
 (C m_z(w,L))\,(a^\vee(t)n_a).
$$
The new coordinates are $(z.x\circ w)\circ s_a=z.x\circ(ws_a)$ by
multiplicativity of `toralAction`. The
[correction recursion](KostantCorrectionTransport.md) `correction_step`
identifies the displayed product with $C m_z(ws_a,L\mathbin{+\!+}[a])$.
In particular the new coroot factor uses the value at the translated
point before the last reflection.

## Comparison and descent

Any witness of `IsCartanTranslate` for the same $z,w$ has the coordinates
of $z'$. The lemma `vector_eq` gives equality of toral vectors, and
[`IsNormalizedKostantLift.unique`](KostantLiftUnique.md) therefore gives
$C'=C m_z(w,L)$ for any normalized lift from that vector to $Y$.
Left cancellation proves the two-lift formula.

Finally, if $\sigma$ satisfies the stated action hypotheses, applying it
to a factorization $C=uv$ gives $\sigma(C)=\sigma(u)\sigma(v)$ with the
two factors still in $U^+$ and $U^-$ respectively. Equivariance of the
adjoint action and $\sigma(Y)=Y$ give a transporter from $\sigma(H)$.
This is `smul_lift`. The two-lift comparison applied to this transporter
gives $C^{-1}\sigma(C)=m_z(w,L)$ with the original choice of $C$.
