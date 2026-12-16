# Even orthogonal pairings as extensions of component characters

`Langlands.Endoscopy.Real.evenLabels` proves
[`EvenLabelsStatement`](EvenLabelsStatement.md). Fix a finite good family
$F$ with $\det(z)=0$. Write $B=F.\mathrm{SOEven}$, $C=F.\mathrm{OEven}$,
$i=F.\mathrm{evenMap}$ and $d=F.\mathrm{evenDet}$. Let $q$ denote $d$ in
multiplicative notation and write $[x]$ for `ofAdd x`.

## One kernel identification for all labels

[`Packet.evenComparison`](../Packet/EvenComparison.md) gives a linear
isomorphism $L:B\simeq\ker d$ with underlying map $i$. It also says that
$d$ is onto exactly when some occurrence has odd dimension. The change of
notation preserves surjectivity, and $d(x)=0$ is the kernel condition
$q([x])=1$. Thus `L.toAddEquiv.toMultiplicative` gives the required group
isomorphism $k$ onto $\ker q$, with underlying value $[i(b)]$ at $[b]$.
This construction precedes the choice of a character of $B$.

## Restriction and twisting

`AddChar.toMonoidHomEquiv` writes an additive character $\tau$ of $C$ as a
homomorphism on the multiplicative group. Its value at $[-x]$ is inverse to
its value at $[x]$, so `MonoidHom.toHomUnitsMulEquiv` makes the values units.
The composite equivalence $e$ satisfies $e(\tau)([x])=\tau(x)$ after coercion
to $\mathbb C$.

Fix a character $\xi$ of $B$ and transport its unit-valued form along
$k^{-1}$ to obtain $\eta$ on $\ker q$. By `Equiv.forall_congr` we can test
$e(\tau)|_{\ker q}=\eta$ at all $k([b])$. Equality of units is equality of
their complex values. Using $k^{-1}(k([b]))=[b]$, the test becomes exactly
$\tau(i(b))=\xi(b)$ for every $b$. Hence `Equiv.subtypeEquiv` restricts $e$
to the desired bijection $E$ between the two fibres, retaining the same
value formula.

Evaluating `ComponentExtension.twist` at $[x]$ shows that twisting $E(\tau)$
by $\chi$ gives $E(\sigma)$ only if
$$
\sigma(x)=\chi([d(x)])\,\tau(x).
$$
Conversely, the formula for every $x$ gives equality of units, then equality
of homomorphisms, then equality in the extension fibre. These steps use
`Units.ext`, `MonoidHom.ext` and `Subtype.ext`. No step requires $q$ to be
onto. If all dimensions are even, including for the empty family, $d=0$
and the multiplier is always one.

## Scope and sources

The occurrence quotients and restriction come from Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §§1.5–1.6, pp. 20–23,
especially Remark 1.6.2(1). Appendix E.1, pp. 195–197, uses twisting of
extensions (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
See also Kaletha, arXiv:2210.02519v2, §7.3, pp. 57–58, following (7.3.1)
(`kaletha-disconnected-2210-02519-v2`, SHA-256
`8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`).
The proof compares finite character labels. Identifying the quotients with
centralizer components and constructing the real packet correspondence
are separate questions.
