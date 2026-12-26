# Proof of the isolated splitting formula

`initialIsolated` proves [InitialIsolatedStatement](InitialIsolated.md), the
isolated case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.2(2)–(3), pp. 122–124. Write $[\sigma]$ for the basis vector at
$j(\sigma)$ and $\phi(\sigma)$ for the parameter. The proof uses the packet
identity on the old component group, then the exponent-zero Jacquet rule.

**Multiplicities.** The private lemma `InitialPairPacket.mult` first
identifies equality of the pulled-back character with equality on the old
generators, using `GoodFamily.addChar_ext` and the fact that $q$ keeps the
old generators. By `PairedPacket.Branching.multiplicity` this condition
distinguishes multiplicity one from zero. The natural multiplicities are
recovered from their complexifications.

**Two constituents.** Apply `GoodFamily.twoChoiceBranching` to the two new
blocks indexed by `Bool`. For each sign $\pm1$ there is a unique occurrence
restricting to the source character with that sign at the first new
generator. If the labels of these two occurrences agreed, the occurrences
would agree because the labels are injective (`P.MultiplicityFree`), and
their value at the new generator would be both $1$ and $-1$. So the labels
are distinct. The private lemma `InitialPairPacket.decompose` checks the
coefficient of every ambient irreducible. Inside the packet the two choices
exhaust the restricting occurrences: every restricting occurrence has value
$\pm1$ at the new generator, and uniqueness applies. Outside the packet
`PairedPacket.Branching.outside` gives zero. Thus $I[t]=[x]+[y]$, and by the
identification of values at $(b,1)$ with the pairing at the first new
generator, the values of $x$ and $y$ at $(b,1)$ are $1$ and $-1$.

**Jacquet lower bounds.** Since $(b,1)\notin\phi(t)$, the pair $2[(b,1)]$ is
not contained in $\phi(t)$, and `UnitaryLine.reduced` gives $F[t]=0$. The
unitary commutation formula then gives $FI[t]=2[t]$. For each chosen
constituent $x$, `UnitaryLine.step` at its parameter
$\phi(t)+2[(b,1)]$ supplies some $[r]\le F[x]$. Writing
$I[t]=[x]+v$ with $v$ effective, $F[x]\le FI[t]=2[t]$, so $[r]\le 2[t]$.
This forces $j(r)=j(t)$, hence $[t]\le F[x]$. This is the private lemma
`InitialPairPacket.lower`. Together these give `InitialIsolatedSplit`.

**Jacquet modules of the constituents.** `UnitaryDerivative.split` shows
$F[x]=F[y]=[t]$. A constituent $[\sigma]\le I[t]$ is $x$ or $y$, since the
coefficient of $I[t]$ at any other basis vector is zero, so $F[\sigma]=[t]$.
