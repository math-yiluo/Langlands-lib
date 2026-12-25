# Proof of the residual shift formula

The theorem `shiftedPairing` proves `ShiftedPairingStatement`. Its two
clauses are proved separately: the private theorem `shiftExtension`
gives the general construction for a fixed involution, and the signed
presentation case applies it to the extension of a word on the full
inducing representation.

## Shifting an extension by a fixed involution

Let $A$ be an equivalence from $\pi\circ\theta^{-1}$ to $\pi$.
Evaluating its intertwining relation at $\theta(m)$ gives
$A\pi(m)=\pi(\theta(m))A$. Multiplication on the left by $\pi(\epsilon)$
gives the conjugated relation
$\pi(\epsilon)A\,\pi(m)=\pi(\epsilon\theta(m)\epsilon^{-1})\,\pi(\epsilon)A$,
since $(\epsilon\theta(m)\epsilon^{-1})\epsilon=\epsilon\theta(m)$.
As $\epsilon^2=1$, the operator $\pi(\epsilon)$ is involutive, hence
bijective, so composing the linear equivalence underlying $A$ with
$\pi(\epsilon)$ gives an extension for
$\operatorname{Int}(\epsilon)\circ\theta$ whose underlying map is
$\pi(\epsilon)A$ by definition.

For the paired action, write the given `FinitePairedAction` as
$A=\chi(a)\,\rho(a)$ with $a$ of finite order. Some positive power
$a^n$ equals one; then $A^n=\chi(a^n)\rho(a^n)=1$, so $A$ has finite
order. Evaluating the intertwining relation at $\epsilon$ and using
$\theta(\epsilon)=\epsilon$ shows that $A$ commutes with $\pi(\epsilon)$,
which has order dividing two. The product of two commuting elements of
finite order has finite order, so $\pi(\epsilon)A$ has finite order in
the endomorphism monoid. The new `FinitePairedAction` takes for its
group the units of $\operatorname{End}_{\mathbb C}(V)$, for its element
the unit defined by $\pi(\epsilon)A$, for its representation the
inclusion of the units, and the trivial character. The original group
and character are not used further.

## Signed presentations

Fix a word $z$ and put $\theta$ for the action of the representative
`R.lift p z.toWeyl`. Under `SignedLifts` this action is
`U.conjugate`: each general linear entry is moved by a permutation and
possibly twisted by the block automorphism, and both operations send
the identity to the identity (the auxiliary lemma `signedEntryOne`),
while the residual coordinate is unchanged. Hence $\theta$ fixes
$(1,\epsilon)$.

The hypothesis `ResidualComponent` gives $\epsilon^2=1$: in its first
case $\epsilon=1$, and in the even orthogonal case $\epsilon$ is either
$1$ or the chosen outer representative $e$ with $e^2=1$. Hence
$(1,\epsilon)^2=1$.

The theorem `sectionPairing` of the module
`Langlands.Endoscopy.Tempered.SectionPairingProof`, applied to the natural
composable translates and to the action of the normalizer on sections,
gives a `FinitePairedAction` for the extension `(R.op p z c).extension`
on the inducing representation `R.linear.inducing p c`. The first
clause applied to this extension and to $(1,\epsilon)$ yields an
extension whose underlying map is
$\pi(1,\epsilon)\circ$ `(R.op p z c).extension`, which is
`R.shifted p z.toWeyl z.s₀ ε c` by definition, together with a
`FinitePairedAction` for it.
