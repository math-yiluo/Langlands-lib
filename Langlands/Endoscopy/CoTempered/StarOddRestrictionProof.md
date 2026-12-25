# Simultaneous restriction for the two iterated inductions

The theorem `starOddRestriction` proves `StarOddRestrictionStatement`, the
bounded induction step behind the odd predecessor in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Theorem C.4.4(1)
and §7.5. The paper peels off equal pairs of blocks one at a time. The Lean
proof does the same by induction on the number of pairs, and it carries the
restriction laws for the full induction $A^l$ and for the shortened
induction $B^l$ through the same induction.

## Auxiliary lemmas

All four lemmas are private to the module. In the first two, $X$ is any
`JacquetSpectrum`, and occurrences are compared through `X.code`,
`X.param` and `X.gen`.

**`extend`.** Assume a restriction law
`PairRestriction X.system X.code s (A ^ l) φ`. Assume also the one-step
law `InitialBounded.Within X A ψ weight cap` and
$\mathrm{weight}(\mathrm{param}\,s+\varphi+\psi)\le\mathrm{cap}$. Then
`PairRestriction X.system X.code s (A ^ (l+1)) (φ + ψ)` holds. Write
$A^{l+1}=A\circ A^l$ and expand $v=A^l(\delta_s)$ as a sum of its
singletons. A nonzero coefficient of $A v$ at $q$ comes from some $p$ in
the support of $v$ with $A(v_p\,\delta_p)_q\ne0$, where $\delta_x$ is the
singleton at the code of $x$. The earlier law gives an occurrence $x$
with code $p$ and $\mathrm{param}\,x=\mathrm{param}\,s+\varphi$, whose
generators agree with those of $s$ on $\mathrm{param}\,s$. Since
$A(v_p\delta_p)=v_p\cdot A(\delta_p)$, also $A(\delta_x)_q\ne0$. The
weight hypothesis is exactly the room that `Within` needs at $x$, so the
one-step law yields $y$ with code $q$ and
$\mathrm{param}\,y=\mathrm{param}\,x+\psi=\mathrm{param}\,s+(\varphi+\psi)$.
The generator comparisons compose, because
$\mathrm{param}\,s\subseteq\mathrm{param}\,x$.

**`peel`.** Let `Y : InitialBounded.Segment X b d` and assume
`SeparatesAt X.system φ` for every `φ`. If
$\mathrm{count}_{(b,d)}(\mathrm{param}\,\sigma)=2l+1$, then there is
an $s$ such that

1. $A^l(\delta_s)=\delta_\sigma$;
2. $\mathrm{param}\,\sigma=\mathrm{param}\,s+l\cdot[(b,d),(b,d)]$;
3. $\mathrm{weight}(\mathrm{param}\,s+l\cdot\mathrm{added}_{b,d}(2))\le\mathrm{weight}(\mathrm{param}\,\sigma)$;
4. `PairRestriction` holds at $s$ for $A^l$ with extra
   $l\cdot[(b,d),(b,d)]$;
5. `PairRestriction` holds at $s$ for $B^l$ with extra
   $l\cdot\mathrm{added}_{b,d}(2)$.

Here $A$ and $B$ are `Y.A` and `Y.B`, and $\mathrm{added}_{b,d}(k)$ is
`JacquetBlocks.added b d k`, which is $k$ copies of $(b,d-2)$ when
$d>2$ and $0$ otherwise. The proof is by induction on $l$ for all
$\sigma$. For $l=0$ take $s=\sigma$. A nonzero coefficient of
$\delta_\sigma$ sits at the code of $\sigma$, so both restriction laws
hold for the identity with zero extra. For $l+1$ the count is at least
$2$, so `Y.remove` gives $r$ with room
$\mathrm{weight}(\mathrm{param}\,r+[(b,d),(b,d)])\le\mathrm{cap}$ and
$\delta_\sigma\le A(\delta_r)$. Applying `PairRestriction.member` to
`Y.source` at $r$ gives
$\mathrm{param}\,\sigma=\mathrm{param}\,r+[(b,d),(b,d)]$. Hence the count
at $r$ is $2l+1\ge1$, and the added pair already occurs in
$\mathrm{param}\,r$. Now apply `PairRestriction.irreducible` with this
containment, separation at $\mathrm{param}\,r+[(b,d),(b,d)]$, the bound
`Y.simple` on coefficients and $A(\delta_r)\ne0$. It shows that
$A(\delta_r)$ is a singleton $\delta_t$. Since $\delta_\sigma\le\delta_t$,
the codes of $\sigma$ and $t$ agree, so $A(\delta_r)=\delta_\sigma$.
The induction hypothesis at $r$ gives $s$, and then:

- item 1 follows from $A^{l+1}(\delta_s)=A(A^l\delta_s)=A(\delta_r)$;
- item 2 follows by substituting the hypothesis for $r$ in the formula
  for $\mathrm{param}\,\sigma$;
- item 3 adds the hypothesis for $r$ to `Y.shrink`, that is,
  $\mathrm{weight}(\mathrm{added}_{b,d}(2))\le\mathrm{weight}([(b,d),(b,d)])$,
  using additivity of the weight;
- item 4 is `extend` with `Y.source`, whose room is the room of $r$;
- item 5 is `extend` with `Y.shortened`, whose room is item 3 followed
  by `Y.bound σ`.

`Y.shortened` gives the one-step law only for targets whose weight is at
most `cap`. Item 3 keeps every step of the shortened induction in that
range.

**`copies`.** $l\cdot[z,z]$ equals $2l$ copies of $z$.

**`family`.** For indices of quadratic spaces, if $G$ is in the same
family as $H$ and as $J$, then $H$ is in the same family as $J$. The proof
checks each case of the constructors.

## The main theorem

Fix the hypotheses of the statement, an occurrence $\sigma$ and a block
$(b,d)$ with $d\ge2$, odd multiplicity and a vanishing full power. Let
`Y := starFamilySpectrum L code jac σ`. The bounded induction hypothesis
gives `J : InitialBounded.Segment Y b d`.

*Separation.* Let $x,y$ be family members with the same parameter and the
same generators on it. Choose tempered coordinates and block labels for
both. The table separation hypothesis applies to `x.val` and `y.val` with
the trace catalog, the presentations and the two labellings. The two
occurrences are in the same family by `family` applied to the membership
conditions, and their parameters agree. The second part of its conclusion,
used with the injective pairing and the generator agreement, gives
`x.val = y.val`. So `SeparatesAt Y.system φ` holds for every `φ`.

*Peeling.* $\sigma$ is a member of its own family, which is checked case by
case on `σ.key.G`, and the parity condition holds by reflexivity. Write the
multiplicity as $2l+1$ and apply `peel` to `J` at $\sigma$. This gives a
family member $s$ with items 1–5.

*The predecessor.* The `PreviousDerivative` uses the operators, the pair
derivative and faithfulness of `J`. It takes the given $l$, the
remainder $n=0$, the base $r=$ the code of $s$, the identity of item 1
for `induced` and the zero-remainder case for `base`. The cuspidal
derivative is `J.cuspidal`. The witness occurrence is `s.val`.

*The restrictions.* The multiplicity minus one is $2l$. By `copies`,
$2l$ copies of $(b,d)$ equal $l\cdot[(b,d),(b,d)]$. Also
$\mathrm{added}_{b,d}(2l)=l\cdot\mathrm{added}_{b,d}(2)$, by `copies`
when $d>2$ and because both sides vanish otherwise. Items 4 and 5 are
stated for the family spectrum. A restriction law there implies the same
law for `tableSpectrum B L code jac` at `s.val`, because forgetting the
subtype keeps codes, parameters and generators.

The module sets `maxHeartbeats` to 1500000 for the main theorem. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.
