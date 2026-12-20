# Passing the pairing through odd multiplicity

This is a consequence of the induction argument in Theorem C.4.4(1) of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, pp. 175–176. The specialization
at multiplicity three is used in the proof of Lemma 7.2.2(3), pp. 123–124.

`PairRestriction S j r A extra` concerns a tempered representation $r$,
embedded by $j$ in the ambient classes. Every constituent of $A[jr]$ has
a tempered label with the indicated extra blocks added to the parameter
of $r$ and with the same generator values at all blocks of $r$.
`of_branching` deduces this from the weighted induction identity
`PairedPacket.Branching`. A nonzero coordinate belongs to the target
packet by `outside`. Injectivity of the inducing pairing and multiplicity
one in the target allow `occurs_iff` to identify the restricted character.
The label, parameter and generator identifications for the packets are
inputs, as is the weighted identity for the induction in question.

Suppose the full derivative at odd multiplicity $k$ vanishes. In
`PreviousDerivative.restrict_odd` the smaller representation used in
`PreviousDerivative` has a tempered label $r$ and both inductions from it
satisfy `PairRestriction`. The formula for the undivided power makes every
coordinate divisible by $(k-1)!$. Thus `PreviousDerivative.single`, given
the one-cuspidal relations of `CuspidalDerivative`, identifies the
shorter induction with a single irreducible. The two restriction laws
identify the two parameters and equate their generator values on the
blocks of $r$.

In `restrict_three`, the starting parameter is $\phi+2(b,d)$ with one
copy of $(b,d)$ in $\phi$ and $d\ge3$. The multiplicity forces exactly
one induction in each direction. Cancelling the two original extra copies
identifies the parameter of $r$ with $\phi$. The second power of the
derivative gives twice the irreducible with parameter $\phi+2(b,d-2)$
and unchanged generator values on $\phi$, including at $(b,d)$.
