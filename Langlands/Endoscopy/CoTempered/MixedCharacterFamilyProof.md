# The tempered tail in a fixed family and its character in case (4c)

`mixedCharacterFamily` proves [MixedCharacterFamilyStatement](MixedCharacterFamily.md). It derives the
parameter and generator values of $\sigma'_0$ in AGIKMS §7.6 from the supplied
`DerivativeSystem.Criterion` and `StarChain.EvenFamilyData.Rule`. The latter gives a
non-tempered quotient for the derivative of order $m-1$. The ascent acts on the
tempered tail $\tau$ of its standard module.

The argument is that of [mixedCharacter](MixedCharacterProof.md) for
`MixedCharacterStatement`. In `StarChain.EvenFamilyData` the standard modules
are indexed only by the tails in the family `D.family`, so `D.Tail σ τ` also
records that $\tau$ lies in the family. The proof uses this membership only by
carrying the witness `D.Tail σ τ` into the conclusion. The auxiliary lemmas of
this module repeat private lemmas of `MixedCharacterProof`, which other modules
cannot import.

## The gap at the bottom

Write $[j]=(\rho,j)$, $d=2x+1$, $t=2y+1$ and $m$ for the multiplicity of
$[d]$ in $\phi$. If $d>2$, both $[d]$ and $[d-2]$ occur. The correction in
`cotValue` depends on the parity of the length and the number of blocks on
the line, so it is the same nonzero factor at both lengths. Equal tempered
generator values would make the co-tempered value at $d$ equal to its own
negative by (4c), contradicting the square-one condition on the generator.
At $d=2$ the formal predecessor has value one and the correction at two is one,
so the tempered generator value is $-1$. In either case `caseC_vanishing`
applies the full derivative criterion to give vanishing at order $m$.

Since $m>1$ is even, the rule gives a witness to `D.Tail σ τ`, retained in
the conclusion together with membership of the tail in the chosen family. Put $L=(m-2)[d-2]$ when $d>2$ and $L=0$ when $d=2$.
The tail parameter $T=$ `C.afterEven` satisfies

$$
T + m[d] = \phi + L.
$$

`count_afterEven` shows that $[d]$ is absent from $T$, while all multiplicities
above $d$ on the line are unchanged. The tail's generator values agree with
those of $\sigma$ on the blocks of $T$.

## The parameter after ascent

Let $B$ be the base of `C.mixed` expressed in natural lengths by `natBlocks`.
In `balance_mixed` the removed multiset is $M=(m-1)[d]+[t]$. It lies in
$\phi$ by `removedA_le`, including when $t=d$. Every block remaining after
subtraction has positive length, and $L$ adds blocks only when $d-2>0$.
Thus converting to positive lengths and back preserves the multiset, giving

$$
B+M=\phi+L=T+m[d].
$$

If $t=d$, cancellation gives $B=T$. `ascendTail` returns $\tau$ itself and
the interval tested by `shifted` is empty.

Otherwise $t\ge d+2$ by parity. Each of $[d+2],[d+4],\ldots,[t]$ occurs
once in $T$. The first derivative in this list is nonzero by
`DerivativeSystem.first_nonzero` since its predecessor $[d]$ is absent and
$d+2>2$. Apply [jacquetAscent](JacquetAscentProof.md) with starting length
$d+2$ and index $(t-(d+2))/2$. Index zero already takes one derivative.
The resulting $\sigma'$ has parameter `residualA` with bottom multiplicity
one. By `balanceA` its parameter $P$ satisfies $P+[t]=T+[d]$. Adding
$(m-1)[d]$ gives $P+M=B+M$, hence $P=B$.

## Recovering the generator values

`jacquetAscent` transports `cotValue`. In `gen_after_ascent`,
`correction_residualA` identifies the correction for $P$ with that for $T$
at every surviving $(c,e)$. The ascent starts above two, so the lemma's
special condition for starting at two is vacuous. Cancel the nonzero correction
and use the tail restriction at the following source blocks.

* If $c=\rho$ and $e+2$ lies in $d+2,d+4,\ldots,t$, the source $[e+2]$
  occurs once in $T$. Its correction agrees with that at $[e]$ by parity.
  The resulting generator value is that of $\sigma$ at $[e+2]$.
* Otherwise `mem_residualA` gives membership of $(c,e)$ in $T$ or identifies
  it with $[d]$. The second possibility satisfies the shift test and is
  excluded here. This leaves the generator value of $\sigma$ at $(c,e)$.

The conclusion concerns the tempered base. The character on the additional
mixed block requires a separate argument.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See Lemma 7.2.3(4c) on p. 125, the formulas for $\sigma'_0$ on p. 132 and
Theorems C.4.3 and C.4.4(2) on pp. 174–176.
