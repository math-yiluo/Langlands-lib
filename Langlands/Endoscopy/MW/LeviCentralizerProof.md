# The invariant cocharacter and the twisted centralizer

`leviCentralizer` proves the [centralizer identities](LeviCentralizer.md)
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1 (10), pp. 55–56.

## Restricting finite geometric outer order

Let $z$ denote the Levi origin, $\alpha$ its adjoint action on $G$ and
$\beta$ the induced action on $M$. By the [adjoint power calculation](../SimultaneousTransfer/AdjointPower.md)
some $\alpha^n$ becomes conjugation by a geometric point $t$ of $G$.
The squares expressing restriction to $P$ and $M$ still commute after
base change and iteration. Consequently $t$ normalizes both $P$ and $M$.
Normalizers commute with base change, so the [joint normalizer formula](ParabolicProof.md)
puts $t$ in $M$. Cancelling the embedding of the base-changed Levi
identifies $\beta^n$ with conjugation by this point of $M$.

## Summing a finite orbit

Start with a central cocharacter $\psi$ of $M$ defining $P$ in $G$.
The iterates $\beta^r\psi$ are central and lift to cocharacters of an
ordinary split component of $M$. They have a common dynamic parabolic
because $\alpha$ preserves $P$. They return to the starting cocharacter
after a positive number of steps by the preceding inner power and
centrality. Summing the lifts over one period gives an invariant
cocharacter. Here the proof uses the periodicity, shift and parabolic
sum lemmas of [LeviCentralizer](../SimultaneousTransfer/LeviCentralizer.md).
The parabolic sum lemma checks root signs, so the sum still defines $P$.

The [universal property](SplitCenter.md) now factors the sum through
$C=A_{\widetilde M}$. The [dynamic parabolic comparison](../../GroupScheme/Rational/ReductiveParabolicContraction.md)
identifies the centralizers in $G$ of this cocharacter and of $C$
with $M$.

## Translating back to the twisted space

The origin $z$ fixes $C$ under its adjoint action. Thus on every test
scheme a point $p$ fixes $C$ exactly when $pz^{-1}$ centralizes $C$ in
$G$. By the preceding comparison this means $pz^{-1}\in M$, the chart
condition for $p\in\widetilde M$.
