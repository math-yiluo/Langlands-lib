# Proof at the split bottom pair with a placement condition

The theorem `Langlands.Endoscopy.CoTempered.mixedComponentEndpointRow` proves
[`MixedComponentEndpointRowStatement`](MixedComponentEndpointRow.md). Its
statement page describes the local comparison of §7.6 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3 (Lemma 7.6.2, printed
p. 135), that it records. The Lean proof uses only the hypotheses of the
statement and follows the proof of
[`MixedEndpointRowStatement`](MixedEndpointRow.md) by
`Langlands.Endoscopy.CoTempered.mixedEndpointRow` in the module
[`MixedEndpointRowProof`](MixedEndpointRowProof.md). The one difference is the
temperedness hypothesis: here only occurrence labels on the group of $q$ or in
standard degree greater than two are assumed tempered, and the field
`placement` of `MixedComponentEndpointRow.Data` puts every class at which the
proof needs temperedness of an occurrence label into that range. The private
lemmas `select`, `first`, `odd_support` and `remainder` in the namespace
`MixedComponentEndpointRow` carry out the three steps below; `through` (a
class in an image $P(z)$ occurs in the image of a class of $z$) and `mono`
($P(\mathrm{atom}\,x) \le P(z)$ when $x$ occurs in $z$) record the additivity
and positivity of the operators on $\mathbb{N}$-valued classes.

## Choosing the constituent (`forced`, `select`)

The bounded pair restriction `InitialBounded.Segment.source`, applied with the
field `bound`, writes the two distinct constituents given by `split` as labels
of members with the same parameter $σ + 2(b,d)$ and the same generator values
on the blocks of $σ$. If the full derivative of each were nonzero, the
criterion `T.system.Criterion` would force the same value at the new block
(`forced`). For $d>2$ it must equal the value of $σ$ at $(b,d-2)$. For $d=2$ it
squares to one and cannot be $-1$. Separation by generator values would give
identical labels, a contradiction. Choose a constituent $v$ with vanishing
full derivative.

## The first derivative of $v$ (`first`)

Since $σ$ lacks $(b,d)$, the multiplicity of $(b,d)$ in the parameter of $v$ is
two, and the top comparison `JacquetTable.top` turns the vanishing full
derivative of $v$ into vanishing of the second power of the derivative on $v$.
The first derivative is nonzero by
`InitialBounded.Segment.first`, so `CuspidalDerivative.highest` makes it a
singleton class $y$. The fields `reciprocity` and `negative` exclude a
tempered $y$. By positivity $y$ occurs in the first derivative of the entire
pair induction from $σ$. The derivative of $σ$ vanishes by the hypothesis
`JacquetOccurrence.Outside`, so the pair formula and the equality `opposite`
of the two singly deleted inductions give twice the positive column at $σ$.
By `base` its only possible non-tempered class is $q$, hence $y=q$. This
proves the first derivative formula and then vanishing at $q$.

## The remaining fields of the row (`odd_support`, `remainder`)

The full pair sends the tempered remainder of the base column to tempered
classes by `unitary`. For the shorter induction on $q$,
`SemisimpleQuotient.heads` places every constituent among the non-tempered
heads of the quotient in `inner`.

Let $u$ be a constituent of the pair induction from $σ$. By `standard` the
positive column at $u$ is its non-tempered head plus a sum of labels of
occurrences with parameter $σ + 3(b,d)$ plus the added block of length $d-2$,
so $(b,d)$ has multiplicity three in each (`remainder`). These labels occur in
the positive column at $u$, so `placement` puts each of them, and every class
of its second derivative, on the group of $q$ or in standard degree greater
than two. The localized temperedness hypothesis then makes these labels
tempered. If the third derivative vanishes on their sum, positivity gives the
same vanishing on each label. `JacquetTable.Previous` at this odd multiplicity
makes the second power twice the label of one occurrence, which `placement`
puts into the same range; it is therefore tempered (`odd_support`). Thus the
second derivative of the sum also has tempered support.

Finally, the non-tempered head at $v$ cannot occur in another positive column
except as its head, since the other terms there are tempered; `injective` then
identifies the two inducing labels. This gives all fields of
`MixedEndpoint.Row`.
