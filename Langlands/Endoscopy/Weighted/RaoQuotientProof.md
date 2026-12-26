# Proof of the compact Levi factor in the unipotent measure formula

`raoQuotient` proves [RaoQuotientStatement](RaoQuotient.md). The notation follows
that page. $L$ is the compact subgroup of $M$ in `LeviAverage`, $a=i(l)$ for
$l\in L$, and $\kappa(l)=a$ viewed as an element of $K$. The source measure is
$\rho=dy\otimes(d\nu\otimes dn)$ on $J\times(E\times N)$, and the parabolic
product is $\sigma=d\bar m\otimes(du\otimes dk)$ on $(A\backslash M)\times U\times K$.

## Conjugation of the radical

For $l\in L$, `LeviAverage.conj` is the topological automorphism
$c_l(u)=a^{-1}ua$ of $U$. Its inverse is $c_{l^{-1}}$, and $U$ is stable because
`LeviAverage.normalizes` holds. The identities $c_{l'}\circ c_l=c_{ll'}$
(`conj_conj`) and $c_1=\mathrm{id}$ (`conj_one`) are group computations in $G$.
The map $(l,u)\mapsto c_l(u)$ on $L\times U$ is jointly continuous (`continuous_conj`).

`LeviAverage.measurePreserving_conj` shows that $(c_l)_*du=du$. The group $U$ is
closed in the locally compact second countable Hausdorff group $G$. So $U$ is
locally compact and second countable, and it has a compact neighbourhood $W$ of
the identity. Put
$$ S=\{c_{l'}(w) : l'\in L,\ w\in W\}. $$
This set is compact because it is the continuous image of $L\times W$. It is
therefore closed and measurable, and $du(S)<\infty$. It contains $W$ because
$c_1=\mathrm{id}$, and a Haar measure is positive on neighbourhoods, so
$du(S)>0$. The composition rule gives $c_l^{-1}(S)=S$:
if $c_l(u)=c_{l'}(w)$ then $u=c_{l'l^{-1}}(w)$, and $c_l(c_{l'}(w))=c_{l'l}(w)$.

The private lemma `map_eq_self_of_preimage_eq` finishes the argument. By
uniqueness of Haar measure in a second countable locally compact group
(`Measure.isMulLeftInvariant_eq_smul`), the Haar measure $(c_l)_*du$ equals
$t\cdot du$ for some $t\ge 0$. Evaluating on $S$ gives $t\,du(S)=du(c_l^{-1}S)=du(S)$.
Since $0<du(S)<\infty$, it follows that $t=1$.

## The source map

The proof writes `source` as a composite of three measure preserving maps.

1. `MeasurePreserving.prod` applied to `joint`, the identity of $E$ and `radical`
   gives $(y,(x,n))\mapsto((l(y),k(y)),(x,s(n)))$. This map takes $\rho$ to
   $(dl\otimes dk)\otimes(d\nu\otimes du)$. The hypotheses supply s-finiteness:
   $dy$ and $dl$ are finite, $d\nu$ and $dn$ are sigma finite, $dk$ is a Haar
   measure on a compact group, and $du$ is a Haar measure on a second countable
   locally compact group.
2. The private lemma `measurePreserving_exchange` exchanges the middle factors
   of a product of four s-finite measures,
   $((l,k),(x,u))\mapsto((l,x),(k,u))$. Its proof composes
   `measurePreserving_prodAssoc`, its inverse and `Measure.measurePreserving_swap`.
   The image measure is $(dl\otimes d\nu)\otimes(dk\otimes du)$.
3. `MeasurePreserving.skew_product` over $L\times E$ gives
   $$ ((l,x),(k,u))\longmapsto\bigl(A\,r(x)l,\ (c_l(u),\ \kappa(l)^{-1}k)\bigr). $$
   The base map is `levi` composed with the swap $L\times E\to E\times L$, and
   it takes $dl\otimes d\nu$ to $d\bar m$. For fixed $(l,x)$, the fibre map is
   the swap $K\times U\to U\times K$ followed by $c_l\times(\kappa(l)^{-1}\cdot)$.
   It takes $dk\otimes du$ to $du\otimes dk$ by `measurePreserving_conj` and the
   left invariance of $dk$ (`measurePreserving_mul_left`). The fibre map is
   measurable because it is continuous in $(l,k,u)$ and depends on $(l,x)$ only
   through $l$.

The composite of 1, 2 and 3 is definitionally `LeviAverage.source`, so
`source` takes $\rho$ to $\sigma$.

## The quotient and the marginal

For $p=(y,x,n)$, unfolding `ParabolicMeasures.quotient`, `quotientProductMap`
and `ParabolicChart.uk` gives
$$ H\,i(r(x)l(y))\,\bigl(a^{-1}s(n)a\bigr)\bigl(a^{-1}k(y)\bigr)
   = H\,i(r(x))\,s(n)\,k(y), $$
with $a=i(l(y))$. This is `LeviAverage.quotient` at $p$, by cancellation in $G$.
As in `parabolicComparison`, the Iwasawa quotient map is continuous
(`continuous_quotientProductMap`). It takes $\sigma$ to $d\bar g$ by
`ParabolicChart.quotientMeasure`. Composing with `source` and rewriting by the
pointwise identity shows that `quotient` takes $\rho$ to $d\bar g$.

The projection $(\bar m,u,k)\mapsto(\bar m,u)$ takes $\sigma$ to
$dk(K)\,(d\bar m\otimes du)$, which is `ParabolicMeasures.marginal`. This uses
`measurePreserving_prodAssoc` and `Measure.map_fst_prod`. Composed with
`source`, the projection is definitionally `LeviAverage.marginal`, so
`marginal` takes $\rho$ to this measure.

## Relation to the sources

The argument is the change of variables behind the compact averages in Arthur,
*The local behaviour of weighted orbital integrals*, §5, pp. 245–247 and §6,
pp. 250–253, in the form used for Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–195. The Lean proof shows
that the compact Levi factor preserves the Haar measure of the radical
directly, with an invariant compact set and uniqueness of Haar measure. It does
not use a modular character.
