# Divisibility on the source packet and the full derivative

`starPacketPower` proves `StarPacketPowerStatement` from
`Langlands.Endoscopy.CoTempered.StarPacketPower`, with the same hypotheses
and universe parameters. The statement page gives the source, Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Definition C.2.1 and
Theorem C.4.3. The proof below is internal to the Library's packet-table
model and does not follow a particular argument of the paper.

Write $P$ and $Q$ for the packets `B.packet σ.key` and `B.packet C.key`,
$s$ and $t$ for the embeddings `tableFiber` of the irreducible classes of
their groups into the ambient labels `TableIrr B`, $F$ for `jac ρ d` and
$n$ for the multiplicity of the block $(\rho,d)$ in the parameter of
$\sigma$.

## The branching identity on the packet

`TopPacketDerivative.of_supported` turns the injectivity of the source
pairing, the bijectivity of the target pairing, the linear independence of
the target characters (`B.Independent C.key`), the twist comparison for an
even orthogonal target and the supported character identity into
`TopPacketDerivative C.row P Q F n s t`. The required multiplicity-freeness
of $Q$ is `TableShortening.simple`, which follows from the injectivity of
the occurrence code. The structure records the weighted branching identity
for the divided matrix
$\operatorname{coeff}(p)(q) = (n!)^{-1}\,(F^n e_{s(p)})(t(q))$
of `DerivativeRank.coeff`.

## Support in the target fiber

Let $j$ be an occurrence of $P$ and $q$ an ambient label with
$(F^n e_{s(P.\mathrm{label}\,j)})(q) \neq 0$. By
`TableJacquetData.Actual.reaches`, the group of $q$ is reached from the
group of $\sigma$ in $n$ Levi steps, and the route hypothesis makes it the
group of the shortened key. So $q = t(z)$ for an irreducible class $z$ of
that group.

## Factorial divisibility on packet members

The private lemma `StarPacketPower.integral` proves
$n! \mid (F^n e_{s(L.\mathrm{label}\,j)})(q)$ for every occurrence $j$ of a
paired packet $L$ and every ambient label $q$, given a
`TopPacketDerivative` and the support property of the previous section. A
zero coefficient is divisible. If the coefficient is nonzero, then
$q = t(z)$, and the divided coefficient at $z$ is nonzero because
$(n!)^{-1} \neq 0$ in $\mathbb{C}$. By
`TopPacketDerivative.existsUnique_member`, the divided row of $j$ equals
`Finsupp.single (M.label k) 1` for some target occurrence $k$. Its value at
$z$ is nonzero, so $M.\mathrm{label}\,k = z$ and the divided coefficient is
$1$. Multiplying by $n!$ and using injectivity of the cast
$\mathbb{N} \to \mathbb{C}$ gives
$(F^n e_{s(L.\mathrm{label}\,j)})(t(z)) = n!$. Applied to $P$, this is the
first conjunct of the statement.

Nothing is proved at irreducible classes of the source group outside the
image of $P$. For this reason the proof does not use
`TableShortening.topOfSupported`, whose divisibility hypothesis concerns
every irreducible class of the source group.

## The full derivative on the packet image

`JacquetSpectrum.Top` lets the source coordinates be any type $I$ with an
embedding into the ambient labels. The proof takes $I$ to be
`Set.range P.label`, the image of the source labeling. The private
definition `StarPacketPower.image` is the paired packet on this type with
the occurrences and pairing of $P$ and labels
$j \mapsto \langle P.\mathrm{label}\,j, j, \mathrm{rfl}\rangle$. The
embedding $s'$ is the subtype inclusion followed by $s$, so
$s'\langle P.\mathrm{label}\,j, \dots\rangle = s(P.\mathrm{label}\,j)$ and
every divided row on a packet member is unchanged.

- `DerivativeRank F n s' t` holds by the support and divisibility proved
  above, since every element of $I$ is a packet label.
- `TopPacketDerivative C.row (image P) Q F n s' t` reuses the injectivity,
  bijectivity, multiplicity-freeness and the weighted identity of the
  packet derivative for $P$. The identity transfers without change because
  it only involves rows at packet labels.

The `Top` structure is built for `tableSpectrum B L code jac`, the Jacquet
spectrum with the original operators `jac`. The target data are unchanged:
the full fiber `B.S.Irr (B.P C.key).group`, the embedding $t$, the packet
$Q$ and the occurrences `C.smaller`. The source occurrence is `σ.occ`.
The ambient codes of source and target agree by definition, the parameter
equalities come from the fields `C.source` and `C.target` of the
shortening, and the generator equalities from
`TableShortening.source_gen` and `TableShortening.target_gen`. This gives
the second conjunct.
