# Mixed induction and the inner occurrence

`Langlands.Endoscopy.CoTempered.mixedRealization` proves
[`MixedRealizationStatement`](MixedRealization.md). It constructs the data
of [`MixedInputs`](MixedInduction.md) on `MixedAubert.counts q N` and locates
the standard module whose head gives each summand induced from a residual
head. The argument concerns the side on which the GL factor is tempered in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6,
pp. 132–135, especially the proof of Lemma 7.6.1
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## Residual coefficients

Apply the assumed [`MixedHeadStatement`](MixedHead.md) at the residual keys.
It supplies the integral transfer identity, the signs and the occurrence of
each $Q_j=F.\mathrm{quotient}(j)$ with multiplicity one and pairing pulled
back along `T.erase`. For the correction packet, transport the diagonal labels
by `MixedHead.identify` and pull each character back along the quotient map
from component representatives. Its value at the correction element is then
exactly the sign in the transfer identity. `Data.diagonal` gives the parameter
of every transported label.

The transfer identity uses all irreducible classes, whereas `F.other` applies
to admissible classes. By `F.factors`, mapping the formal character on
admissible classes along the forgetful map gives the complex coefficients of
the full composition sum. Outside the image of that map the coefficient is
zero, hence the integral multiplicity is zero as well. Thus `other_factor`
can use `F.other` and `Data.detects₀` for every class with nonzero multiplicity
different from the head.

## One packet for each tempered parameter

For an occurring residual class $c$ with tempered parameter $\phi$, apply
[`Summands.trace_scalar`](../Classification/SummandTrace.md) to the splitting
of the mixed induction, taking the identity endomorphism and all scalars one.
This writes its character as the sum over the marked summands of `N` at $c$.
`Data.tempered` writes the same character on every test as a sum over an
occurrence of $c$ in a tempered presentation. Both expressions use the given
ambient Haar measure.

In `compare_sums`, linear independence of the ambient characters identifies
the two formal sums of singletons with coefficient one. At any label the
coefficient is its multiset count cast to $\mathbb C$, so all counts agree.
Only then do we forget admissibility. The equivalence `mark` attaches the
admissibility witness to an index of `N`, as required by `MixedAubert.counts`.

Use the same tempered presentation for every such $c$ at $\phi$. Index its
ambient labels by pairs of a residual occurrence and a summand. The occurrence
bijection preserves labels, and multiplicity freeness makes the transported
labels injective on these pairs. Fixing the first coordinate gives a submultiset
of the packet. Distinct residual classes require different first coordinates,
so the sum of their two submultisets also lies in the packet, with no repeats.
This proves the two bounds after the character comparison. Every member has
parameter `M.extend φ`, giving `extendsParam`. Since `M.extend` is injective,
these multisets define a packet function on extended parameters. Use the
empty multiset for unused parameters.

## The quotient and the surviving summands

For the smaller induction use the occurrences themselves as indices. Its row
at $j$ consists of $a(j,l)=L.\mathrm{matchOcc}(j,l)$ as $l$ runs through the
inner summands. Injectivity of `L.matchOcc` gives both bounds by the same
finite argument. The outer standard module at $(j,l)$ is `V.standard` at
$a(j,l)$. Its head is non-tempered by `V.positive` and `Data.detects`.
Equality of two such heads implies equality of their indices $a(j,l)$ by
`V.head` and `V.distinct`.

At $Q_j$, write $f_l$ for the maps in `Data.surjection` and $i_b,p_b$ for
the inclusions and projections of the mixed splitting. The quotient matrix
in `split_quotient` has entries $p_b f_l$. For target vectors $(y_b)_b$,
choose $(x_l)_l$ with $\sum_l f_l(x_l)=\sum_b i_b(y_b)$. Applying $p_b$
recovers $y_b$ by orthogonality and retraction. This proves simultaneous
surjectivity and finishes the construction of `MixedInputs`.

Apply [`mixedInduction`](MixedInductionProof.md) and transport its injectivity
and disjointness conclusions back through `mark` to `N`. For every summand
$b$ induced from $Q_j$, [packet counting](../Packet/InductionCountingProof.md)
now gives

$$m_y(N.\mathrm{label}(Q_j,b))=m_{q.\mathrm{residual}}(Q_j)=1.$$

Finally apply `SemisimpleQuotient.heads` to the quotient at this very $j$.
The heads for different $l$ are distinct by injectivity of `L.matchOcc` and
of the ambient head assignment. The row for $b$ therefore supplies an $l$
with label `V.quotient (L.matchOcc ⟨j,l⟩)`. This retains the inner occurrence
needed for the pairing comparison. The transfer implication, the comparisons
of inductions and the surjections remain hypotheses. The multiplicity
conclusion here concerns summands over the specified residual heads.
