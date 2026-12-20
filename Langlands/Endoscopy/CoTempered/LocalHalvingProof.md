# The reflection test on a local packet induction

`Langlands.Endoscopy.CoTempered.localHalving` proves `LocalHalvingStatement`.
Fix a presentation `p` at `x`, an occurrence matching `N`, and a splitting `S`
of the normalized inductions `R.ind p c`. Assume that the packet at `x` is
multiplicity-free. The first conclusion tests a scalar identity for every
word on the inclusions supplied by `S`. The second reduces the test for the
single reflection to one inclusion per residual occurrence under the further
pairing and comparison hypotheses.

## Why the chosen inclusions suffice

Fix a residual occurrence $d$ of class $c$. The label of a summand $b$ is
the ambient label of `N.matchOcc ⟨d,b⟩` by `N.preserves`. Hence equality of
two such labels gives equality of the matched occurrences by multiplicity
freeness, then equality of the summand indices by injectivity of `N.matchOcc`.

Write $i_b$ and $q_b$ for the inclusion and projection in `S c`. For any
intertwiner $f$ from the model of $b$ to the induction, $q_k f$ vanishes for
$k\ne b$. Indeed, `Representation.IsIrreducible.bijective_or_eq_zero` would
otherwise give a bijection. The induced equivalence identifies the two
irreducible classes by `SmoothRep.irreducibleIsoClass_eq_of_equiv`. Each
chosen model represents its own label by `IrreducibleIsoClass.exists_eq`,
contradicting distinctness. The splitting identity therefore gives

$$
f(y)=\sum_k i_k q_k f(y)=i_b q_b f(y).
$$

Thus a scalar action on $i_b$ gives the same action on $f$. Taking $f=i_b$
gives the converse. This proves `acts_iff_onSummand` for arbitrary words.
Taking $f=A i_b$ for any self-intertwiner $A$ also proves invariance of
$\operatorname{im}i_b$.

## The two prescribed signs

`oppositeReflectionSigns` only requires `p.t = 1`, `B.Paired x`, injectivity
of the ambient pairing, `R.Realizes p N` and two distinct summands $b,b'$
over the same $d$. Let $s$ be the class of `p.component p.flipAll`.
The two characters agree on the retained generators by the restriction
identity in `Realizes` and `BlockProjection.pad_e`.

By `p.places` every other generator comes from an inserted good block.
Given such a block, it is the unique good index because `p.t = 1`. The
component sum for `flipAll` has one term and the residual component is zero.
Both inserted copies give that same generator $s$ by `p.inserts` and
`GoodFamily.gen_eq`. If there is no good index, the retained generators
already exhaust the family.

Equality at $s$ would now imply equality of characters by
`GoodFamily.addChar_ext`. Injectivity of the pairing and of `N.matchOcc`
would give $b=b'$. Since both values lie in $\{1,-1\}$, the value for $b'$
is the negative of the value for $b$.

## Propagating the action

For a requested summand $b'$ over $d$, take $b$ from `R.Distinguished`.
If $b=b'$ the given action suffices. Otherwise `ComparesPairs` identifies
`P.part false` and `P.part true` with the ranges of $i_b$ and $i_{b'}$ in
this very induction. Apply `oppositeEigenvalues` to the tempered operator
and transport in `AubertComparison`. Ordinary proportionality gives
`OppositeActions` directly. For proportionality on the two supports, the
invariance proved above supplies the extra premise, so the comparison again
gives `OppositeActions` with a common constant.

Use the two prescribed signs as the values at `false` and `true` in the
last clause of `OppositeActions`. The action on $i_b$ gives the scalar on
its whole range, hence the opposite scalar on the other range and on
$i_{b'}$. This proves the unshifted scalar formula for `p.flipAll`. The
comparison data and the distinguished action remain hypotheses. This step
makes no assertion of action for other words from the reflection alone.

## Source

The argument implements the reduction to one direct summand at the end of
§6.3 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
See §1.10, pp. 30–31, for the component formula and the summand form of
(LIR), and §6.3, pp. 106–108, especially Lemma 6.3.2 and the use of
Corollary B.3.3 in its proof. The projection argument explains how the
summand formulation applies to the quantification over maps in `R.Acts`.
