# Commutation with the quotient character

Let $H$ be open in $G$ with the two cosets and involution $\epsilon$ specified by
`D : IndexTwo H`. Let $W$ denote twisting by the character with kernel $H$ and value
$-1$ at $\epsilon$. The kernel equality `character_ker` ensures that $W$ acts on
smooth representations. Write $R$ for restriction to $H$. The identity on vectors
gives `twistRestriction`, a natural isomorphism $RW \simeq R$.

For `C : TerminalData D ι` and any degree $k$, `TerminalData.twistIso` gives
$$
T_k W \simeq W T_k,
$$
where $T_k$ is the full signed terminal functor. The comparison holds before imposing
any support or length assumption. It applies in particular at a fixed terminal degree
for the representations under consideration.

The proof uses the signed construction in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B,
§§B.4–B.5. The character in the twist lemma at the end of §B.5 is extended with value
$1$ at the involution. The following argument handles the quotient character directly.
For $A$ let $f: RWA \to RA$ be the identity on vectors. The outside operator on
$WA$ is the negative of the operator on $A$, so the pair $(-f,f)$ satisfies the
conjugacy equation of `map_component`. The connected terminal functor is additive.
Its map on $f$ therefore intertwines the signed terminal operator for $WA$ with the
negative of the one for $A$. By `full_epsilon` these are exactly the outside actions
needed on the two sides. The natural isomorphism on restriction `twistRestricted`
thus lifts by `liftNatIso`. This last construction applies to any natural isomorphism
on restrictions satisfying the outside equation. It uses the two cosets for
equivariance and the equality of underlying linear maps for naturality.
