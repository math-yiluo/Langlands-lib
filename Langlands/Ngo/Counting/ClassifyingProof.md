# Computing the two classifying groupoid masses

`Langlands.Ngo.Counting.classifying` proves
[`ClassifyingStatement`](Classifying.md). The two computations come from
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–4 and
Examples 8.1.7–8, pp. 136–138 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
They work over any characteristic-zero coefficient field $K$.

The point coordinate of a twisted point lies in `PUnit`, so projection to
the twist is a bijection `twists` onto the group. An arrow labelled by
$h$ takes the twist $p$ to $hp\sigma(h)^{-1}$.

## Finite groups

The character $\chi$ is invariant under $\sigma$, so `twistWeight` gives
an object weight constant along arrows. The finite group $P$ acts on the
finite type of twisted points. Applying `IsFinite.actionCategory` and
`weightedCard_actionCategory` from
[the finite action formula](../../CategoryTheory/GroupoidCardinality/Basic.md)
and reindexing by `twists` gives the mass

$$
\frac{1}{|P|}\sum_{p\in P}\chi(p).
$$

For the trivial character the numerator is $|P|$, which is nonzero in
$K$. Otherwise `characterSum` chooses $t$ with $\chi(t)\ne 1$. Left
translation by $t$ permutes $P$, so multiplying the sum by $\chi(t)$
leaves it unchanged. Thus the sum vanishes. This works for noncommutative
$P$ as well.

## The multiplicative group

Let $q=|k|$, $P=\bar k^\times$ and $\sigma$ be geometric Frobenius.
For twists $p,p'$ put $r=p'p^{-1}$. Since $q-1=|k^\times|>0$,
`IsAlgClosed.exists_pow_nat_eq` gives a root $u$ of $u^{q-1}=r$, which
is nonzero because $r$ is a unit. Take $h=u^q$. The identity
`FiniteField.geometricFrobenius_eq_iff` gives $\sigma(h)=u$, hence

$$
hp\sigma(h)^{-1}=u^{q-1}p=p'.
$$

This constructs an arrow between any two objects. It is invertible in the
action groupoid.

For an endomorphism the label equation reduces by cancellation to
$\sigma(h)=h$. The image of every unit of $k$ satisfies this equation
because $\sigma$ is a $k$-algebra automorphism. Conversely the equation
implies $h^q=h$, so the arithmetic Frobenius fixed-field criterion
`FiniteField.frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff` puts the
value of $h$ in the image of $k$. Its preimage is nonzero and unique.
Thus `endEquiv` identifies $k^\times$ with the endomorphisms of each
object $x$, giving $|\operatorname{End}(x)|=q-1$.

`Groupoid.isoEquivHom` supplies the inverse arrow for each endomorphism.
Under `Aut.isoEquiv`, the automorphism attached to $t\in k^\times$ still
has the field inclusion of $t$ as its forward label. Multiplication in
`Aut` composes the second factor followed by the first. The label of that
composite is the first label times the second, so multiplicativity of the
inclusion makes the bijection a group isomorphism.

The twist $1$ therefore represents the unique isomorphism class. The
singleton family of this representative maps bijectively to the skeleton,
which proves finiteness of the classes. Together with `endEquiv` this
establishes `IsFinite`. Applying `weightedCard_eq_sum` to the singleton
family leaves the single term $1/(q-1)$, with $q-1$ cast into $K$.
