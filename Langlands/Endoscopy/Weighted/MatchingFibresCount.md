# Proof of the fibre count of the descent parametrization

`Langlands.Endoscopy.Weighted.matchingFibreStatement_holds` proves
`Langlands.Endoscopy.Weighted.MatchingFibreStatement`, the fibre count of
§5.4, p. 153, of J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009) (W4). The proof is group theory on the fields
of `DescentFamily`; it follows the double coset count of §3.11 of
J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue*. No
finiteness of the indices is assumed: the identities hold with the
convention of `Nat.card` and `Subgroup.relIndex` that an infinite
cardinality or index is $0$.

Fix a member $p$ of component $i$ and write $I=I_i$, $N=N_i$,
$C=Z_G(\phi(p))$, $S'=C\cap I$ and $N'=N$, both viewed as subgroups of the
group $I$ (`Subgroup.subgroupOf`). Let $K=S'\sqcup N'$ be their join in $I$.
Conjugation is the right action $g\cdot x=g^{-1}xg$ of
`TwistedSpace.conj`, so `conj (x * y) = conj y ∘ conj x`.

## Auxiliary lemmas

The namespace `MatchingFibresCount` holds `conj_one` (conjugation by $1$
is the identity) and the symmetry (`isConjugate_symm`), transitivity
(`isConjugate_trans`) and monotonicity in the subgroup
(`isConjugate_mono`) of `TwistedSpace.IsConjugate`.

`isConjugate_conj_iff`: for $g,g'\in I$, the conjugates of $\phi(p)$ by
$g$ and by $g'$ are $N$-conjugate if and only if $g'g^{-1}\in K$.

- If $n\in N$ carries the first to the second, then $s=gng'^{-1}$ fixes
  $\phi(p)$, and $g'g^{-1}=s^{-1}\,(gng^{-1})$ with $s^{-1}\in S'$ and
  $gng^{-1}\in N'$ by normality.
- Conversely, since $N'$ is normal in $I$, `Subgroup.mul_normal` writes
  $g'g^{-1}=sn$ with $s\in S'$, $n\in N'$. Then $g'=s\,n\,g$, and the
  element $g^{-1}ng\in N'$ carries the conjugate by $g$ to the conjugate by
  $g'$, because $s$ fixes $\phi(p)$.

`card_fibre`: the members $M$-conjugate to $\phi(p)$ are in bijection
with the right cosets $K\backslash I$, so their number is
`K.index`. By `covers`, choose for each $g\in I$ a member $F(g)$ of
component $i$ that is $N$-conjugate to the conjugate of $\phi(p)$ by $g$; it
is $M$-conjugate to $\phi(p)$ because $N\le I\le M$. By `separates` and
`isConjugate_conj_iff`, $F(g)=F(g')$ if and only if $g'g^{-1}\in K$, so $F$
descends to an injective map on `Quotient (QuotientGroup.rightRel K)`. It is
surjective by `conj`: a member $q$ that is $M$-conjugate to $\phi(p)$ has
component $i$ and is the conjugate of $\phi(p)$ by some $g\in I$, and then
`separates` gives $F(g)=q$. The equivalence
`QuotientGroup.quotientRightRelEquivQuotientLeftRel` identifies the right
coset space with $I/K$.

`card_mul_relIndex`: by `centralizer_le` and `le_levi`,
$C\cap M=C\cap I$, and since $N\le I$, $C\cap N=N\cap(C\cap I)$. Hence
$[C\cap M:C\cap N]=[C\cap I:N\cap(C\cap I)]$, which is the index of $N$ in
$C\cap I$ (`Subgroup.inf_relIndex_right`), equal to the index of $N'$ in
$S'$ (`Subgroup.inf_subgroupOf_right`, `Subgroup.relIndex_subgroupOf`)
and, as $N'$ is normal in $I$, to the index of $N'$ in $K$
(`Subgroup.relIndex_sup_right`). With `card_fibre`, the left side of the
count becomes `K.index * N'.relIndex K`, which is `N'.index`, that is
$[I:N]$, by `Subgroup.relIndex_mul_index`.

## The statement

`matchingFibreStatement_holds` rewrites the hypothesis on `connected` to
obtain the first identity from `card_mul_relIndex`. For a surviving
component, a member $M$-conjugate to $\phi(p)$ has the same component by
`conj`, so it is surviving; the restricted fibre is therefore equivalent
to the full one, and the hypothesis $[I_i:N_i]=c$ gives the second
identity. All cardinalities and indices are `Nat.card` and
`Subgroup.relIndex`, and no finiteness is used.
