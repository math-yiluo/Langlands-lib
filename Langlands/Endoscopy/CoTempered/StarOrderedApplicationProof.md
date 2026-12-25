# Proof of the scalar action using ordered transfer

`Langlands.Endoscopy.CoTempered.starOrderedApplication` proves
[`StarOrderedApplicationStatement`](StarOrderedApplication.md), with the
same universe parameters. It is a conditional form of the scalar assertion
of Theorem 1.10.5(2) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), and
combines the one-factor tests of Corollary 6.5.2 and §7 with the scalar
reduction. The proof only applies the implications collected in
`StarOrderedLemmas` and the hypotheses of the statement. Its own arguments
are the transport of the hypotheses to the degree restriction, a strict
degree bound and a case distinction for compatibility.

Write $R$ for `StarBounded.cut G.degree L`, the local system with the
occurrences of degree above that of $G$ removed, and $F$, $U'$, $C$ for the
restricted field, Aubert family and packet coordinates, as in the statement.

## Passing to the degree restriction

* The field `restrict` gives `PacketInput` and `TemperedInput` for $R$ at
  $G$.
* `StarTablePairings R G` follows from `StarTablePairings L G`. An
  occurrence of $R$ at a key of degree at most that of $G$ is an occurrence
  of $L$ with this degree bound, and its pairing is the pairing of $L$.
  Injectivity follows by projecting to the occurrence of $L$, and
  surjectivity by lifting each preimage with its degree bound.
* The field `family` turns `Assigned`, `Star` and `Virtual` for $U$ into the
  same conditions for $U'$.
* `StandardRange` for the table of $R$ is assembled from the fields of the
  hypothesis on $L$, which do not involve the occurrences.

## Ordered transfer and the swap assembly

The field `transfer`, applied to `order`, `image`, `lifting`, the tempered
input and the trivial endpoint, $U'$ and its three conditions, $C$, $F$, the
models $M$, the reflections $I$ and `OrderedSwap.Data`, gives three
conclusions on $R$:

* ECR2 at the key of every co-tempered parameter of $G$;
* `SwapAnalysis` for $U'$ and the field models of $F$;
* for every key in range and every presentation, co-temperedness of the
  residual parameter and the product character relation on the residual
  packet.

The field `assembly`, applied to `geometry`, the first two parts of
`UntwistedGL.identity` (`EqualExponentStatement` and
`CoTemperedRowsStatement`), the packet and tempered inputs of $R$, this
ECR2, the assignment of $U'$, $C$, the field models of $F$, the standard
range, `SwapAnalysis`, the charts $Y$ and `ChartAnalysis`, gives `Factors Y`,
`Normalized` and `ResidualScalars` at every presentation in range, and for
each presentation in range a `SwapGeometry` whose reflection condition holds
when the presentation has one GL block.

## Dual induction and the packet steps

The theorem `swapGeometry` applies to $R$, $G$, the packet and tempered
inputs, the pairing bijections and the assigned family $U'$. At each key in
range (its group is $G$ or has smaller degree) it gives multiplicity
freeness of the packet, `DualInduction` once a `SwapGeometry` exists for
every presentation, which the assembly supplies, and the diagram stages
used below. These facts, with those of the previous section, form
`StarOrderedInputs R G U'`, so the supplied hypothesis gives
`StarPacketSteps` on `starScope R G (F.domain (R.ops G.extension))`.

## The distinguished tests

Fix $x$ in range and a presentation $p$ with $p.t = 1$. The field `balance`
of the presentation reads
$\deg x = \deg p.\mathrm{residual} + 2\sum_{j} \dim(p.\mathrm{gl}\,j)$.
Each block dimension is the product of the positive dimensions of its Weil
and Arthur parts, and the list of block dimensions has length $p.t = 1$, so
the sum is positive (the private lemma `residual_lt`). Hence
$\deg p.\mathrm{residual} < \deg x \le \deg G$. The residual parameter is
co-tempered by the field `co` of the swap geometry of $p$, so
`swapGeometry` at the residual key, in its smaller-degree case, gives
multiplicity freeness of the residual packet.

For counting data $N$ with `Realizes p N`, the field `tests`, applied to
`field`, $R$, $G$, the packet input, $F$, $C$, the standard range, the
labels $W$, the packet steps, the supplied `StarOneDiagram`, `Normalized p`
and this multiplicity freeness, gives `HasStarTests` and, from multiplicity
freeness at $x$, `Distinguished` for every splitting. Hence
`StarDistinguishedAt R x`, and the field `action` turns it into
`StarDistinguishedAt L x`. This is the first conclusion.

## The scalar action

Let $\psi$ be co-tempered for $G$. By the field `bound` it suffices to prove
`Scalar` for $R$ at $G.\mathrm{key}\,\psi$. The theorem `scalarReduction`
proves it from the packet and tempered inputs, the pairing bijections, the
assignment of $U'$, `DualInduction` at the top key and a tower for every
realized splitting with the stages `DiagramStages R G U'`. The theorem
`packetCharts` provides these towers from `Factors Y` and the following
facts at every key $x$ in range.

* `Compatible` (the private lemma `compatibleAt`). If the group of $x$ is
  $G$, the second part of `aubertRestriction`, applied to the row of $U'$ at
  $x$ and its assignment, gives it from the packet input and
  `DualInduction`. Otherwise the degree of $x$ is smaller than that of $G$,
  and it is part of the packet input of $R$.
* Multiplicity freeness, from `swapGeometry`.
* `Normalized` and `ResidualScalars`, from the assembly.
* For $p.t = 1$, the diagram stages at each realized splitting. They come
  from the last conclusion of `swapGeometry`, applied to the swap geometry
  of $p$, its reflection condition and the `HasStarTests` of the previous
  section.

The statement keeps the ordered data, the charts and their analysis, the
packet steps and the one-factor diagrams as hypotheses. The proof constructs
none of them.
