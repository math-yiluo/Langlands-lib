# Recovering the standard data with splitting on support

[`initialRecoveryOnSupport`](InitialRecoveryOnSupport.md) reconstructs the
standard multisegment, the residual parameter and its generator values.
This is a conditional form of Atobe–Mínguez, *The explicit Zelevinsky–Aubert
duality*, Proposition 5.4, p. 398, in the segment convention of AGIKMS,
Lemma 7.2.2(2), p. 123. Write $[s]$ for the basis vector at $j(s)$,
$\widehat s$ for the index $a(j(s))$, and $\phi$ for the parameter of
$\sigma$.

## Reduction and transport

`Recovery.transport` intertwines the ordered Jacquet products
`initialProcess D φ l` and `initialProcess D' φ l` by Aubert duality.
It uses `AubertDerivative.power` at zero and `AubertDerivative.comp`
along the positive exponents of `ascentJacquet` and along the list.
For any list $l$ of distinct classes in `initialOnes φ`, `reduce` applies
`initialReduction` and transports its action on $[\sigma]$. The dual
product sends the basis vector at $\widehat\sigma$ to a positive multiple
of the basis vector at $\widehat\tau$ for a reduced $\tau$. The original
reduction gives its parameter and signs and bounds its multiplicities at
length one over $l$ by one.

## Undoing the derivatives

`undo` inducts on $l$. For the empty list the product is the identity,
so injectivity gives $\tau=\sigma$. For a list starting with $b$, the
product acts by its tail first. Applying `reduce` to the tail gives $r$
and a positive coefficient. The induction hypothesis relates the standard
data at $\widehat\sigma$ and $\widehat r$. The tail removes no block on
$b$ by `outside`, so $r$ has the original multiplicities there.

Let $k=\lfloor\phi(b,1)/2\rfloor$, using $\phi(b,1)$ for the
multiplicity, and let $y$ be `initialHeight φ b`. `InitialZero` at $r$
gives vanishing of the $(k+1)$-st power at zero.
`AubertDerivative.power_zero_iff` transports it to $\widehat r$. The
remaining product on $b$ takes the positive multiple at $\widehat r$ to
the given positive multiple at $\widehat\tau$. Thus `InitialStandardStep.step`
adds `initialSegment b y` to the multisegment at $\widehat\tau$ to give
that at $\widehat r$. It also exhibits the residual member at
$\widehat r$ in the induction from that at $\widehat\tau$ with exponent
`initialUnits φ b`, equal to $k-1$ for $y>0$ and $k$ otherwise.

For this power of induction, `support_step` traces any nonzero coefficient
through an intermediate constituent. Thus `restrict_power` iterates
`PairRestriction`, adding one pair at each step and preserving all old
generator values. Combining with the induction hypothesis gives the sum of
segments, the sum of added pairs and character restriction for the full list.

## The residual character

Take the list of all classes in `initialOnes φ`. Its reduced member $t$
is discrete by `ones_bound`. `InitialStandardStep.fixed` and `tempered`
identify $\widehat t=j(t)$ with residual member $t$ and empty multisegment.
The lemma `sum_segments` gives `initialStandard φ`, since only even
multiplicity classes of positive height contribute segments. `initialRebuild`
identifies the reconstructed parameter with `initialRest φ (initialPositive φ)`.
It also shows that except at $(b,1)$ for $b$ in `initialGaps φ`, every
surviving label occurs in the parameter of $t$. Its value follows from
`undo` and `initialReduction`, with the sign negated on `initialEven φ`.

For a gap $b$, the lemma `isolated` runs the calculation with $b$ omitted
from the list. The result $t'$ retains the original multiplicities on $b$.
Height zero and the oddness hypothesis force the only length there to be
one. All other length-one multiplicities are at most one. The restriction,
commutation and supported rank-one rules now give
[`initialExchangeOnSupport`](InitialExchangeProof.md) at $t'$. Its dual has
the same parameter and the opposite value at $(b,1)$. The tempered readout
and `undo` transport that value to the residual member at $\widehat\sigma$.
Omission of $b$ kept the value at $t'$ equal to the original one, proving
the remaining sign change.

[`initialRecovery`](InitialRecovery.md) follows by applying
`InitialRankOne.onSupport` at each gap and retaining all other rules.
