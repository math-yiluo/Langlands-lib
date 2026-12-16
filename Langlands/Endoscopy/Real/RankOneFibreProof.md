# The refined fibre and corrected coset trace of an invariant line

`Langlands.Endoscopy.Real.rankOneFibre` proves
[`RankOneFibreStatement`](RankOneFibreStatement.md) with independent universes
for $G,A,C,D$. Let the discrete group $A$ act on $G$ by $\varphi$, let
$\xi$ be an invariant continuous character of $G$, and assume $a^2=1$
and $\xi(g)^2=1$ for all $a,g$. Fix an isomorphism $q:C\simeq A$ with $C$
abelian and a surjection $p:D\twoheadrightarrow C$.

For an extension $l$ of the trivial character of $\ker q$, `lineFibre` pairs
two actions on complex lines. Their scalars are

$$
 L_l(r)=l(p(r)),\qquad P_l(g,a)=\xi(g)l(q^{-1}(a)).
$$

## Containment and distinctness

`characterLine_irreducible` gives irreducibility of $P_l$. Its scalar squares
to one since both $\xi(g)^2$ and $l(q^{-1}(a^2))$ are one. Hence
`characterLine_unitary` applies. The identity isometry realizes containment
on restriction, since `lineFibre_restrict` gives $P_l(g,1)=\xi(g)$.
If $e$ intertwines $P_l$ and $P_k$ by a continuous linear equivalence,
`lineFibre_rep_injective` evaluates the intertwining identity at $(1,q(c))$
on the vector $1$. Linearity gives $l(c)e(1)=k(c)e(1)$. Since $e(1)\ne0$,
the characters agree at every $c$.

For the labels the proof applies
[`refinedIrreducibleLabel`](RefinedIrreducibleLabelProof.md) to the trivial
character of $\ker q$. The identity equivalence of $L_l$ with its scalar model
gives irreducibility and a nonzero fixed vector for $\ker(q\circ p)$. If
$L_l$ and $L_k$ are equivalent, both indices classify $L_l$, so uniqueness
gives $l=k$. Conversely, for any finite-dimensional irreducible label with
such a vector, the classification gives an equivalence to some $L_l$.
Its inverse witnesses coverage in `RefinedFibre.IsCorrespondence`.

## Twists and the weighted trace

`scalar_dual_character` gives $\operatorname{tr}(L_l^\vee(r^{-1}))=l(p(r))$.
For a component character $\chi$, suppose the dual trace for $k$ is that
for $l$ multiplied by $\chi(q(p(r)))$ for all $r$. Given $a\in A$,
`lineFibre_twist` chooses $r$ with $p(r)=q^{-1}(a)$ and obtains
$k(q^{-1}(a))=\chi(a)l(q^{-1}(a))$. Multiplying by $\xi(g)$ shows that the
identity linear homeomorphism intertwines the twisted action with $P_k$.

Now fix $r\in D$ and put $a=q(p(r))^{-1}$. The correction character
$\epsilon$ acts on the Hilbert side alone. In `lineFibre_operator` the
factor $l(p(r))$ from the dual trace cancels $l(p(r))^{-1}$ from $P_l(1,a)$,
leaving $\epsilon(a)\,\mathrm{id}$. By `lineFibre_restrict` the action used
in the integral is the original one. For any subgroup $H\le G$ equipped
with its Borel measurable space and any measure $\mu$ on it, assume
$h\mapsto f(h)\xi(h)$ is integrable. `characterLine_trace` supplies the
trace with identity insertion. Applying `twistedTrace_scale` gives the same
weighted trace for every $l$,

$$
 \epsilon(a)\int_H f(h)\xi(h)\,d\mu(h).
$$

## Relation to the coset formula

The containment convention, the correction on the Hilbert side and the dual
at the inverse follow Kaletha–Mezo, §5.2, (5.2.5) on p. 33 and the discussion
after Lemma 5.2.5 on p. 36, and §6.1, (6.1.1) on p. 38
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
This proves the independence of the weighted term for this line model,
motivated by AGIKMS, Appendix E.1, (ECR) and items (5)–(6), pp. 196–197
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The geometric identification of the groups, the choice of correction and
the matching of tests lie outside this calculation.
