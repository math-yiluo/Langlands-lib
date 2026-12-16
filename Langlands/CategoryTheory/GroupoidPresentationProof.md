# Weighted cardinality with repeated representatives

`Langlands.GroupoidCardinality.presentation` proves both parts of
[`PresentationStatement`](GroupoidPresentation.md). The proof works directly
with the sum over the skeleton in [`weightedCard`](GroupoidCardinality.md).

## Finiteness

Send each index $i$ to the class $q(i)$ of $r_i$ in `Skeleton C`. Applying
the covering hypothesis to the chosen object of each class shows that $q$
is surjective. Hence the skeleton is finite.

For each $i,j$, the map $f\mapsto(j,f)$ embeds $\operatorname{Hom}(r_i,r_j)$
in the finite type `ArrowsTo r (r i)`. In particular, each $r_i$ has finitely
many endomorphisms. An isomorphism $x\cong r_i$ identifies the endomorphisms
of $x$ with those of $r_i$ by conjugation. All these arrows are invertible,
so this proves the automorphism condition of `IsFinite C` for every object.

## Contribution of one class

Fix a class $s$, its chosen representative $x$, and the fibre
$J=\{i\mid q(i)=s\}$. Write $d=|J|$ and $m=|\operatorname{Aut}(x)|$.
For $i\in J$, the lemma `card_arrowsTo` uses `Nat.card_sigma` to count
arrows by target index. If $j\notin J$, any arrow $r_i\to r_j$ would give
an isomorphism and thus contradict $q(j)\ne s$. If $j\in J$, choose
isomorphisms $e_i:r_i\cong x$ and $e_j:r_j\cong x$. Then `Iso.homCongr`
gives the bijection $f\mapsto e_j\circ f\circ e_i^{-1}$ from this hom set
to the endomorphisms of $x$. The outgoing arrow count is therefore $dm$,
including a separate copy of the same hom set for every repeated target.

`Finset.sum_fiberwise` groups the family sum by $q$. Invariance of the weight
makes every numerator in the fibre equal to $a(x)$. Surjectivity gives
$d>0$, so its image in the characteristic-zero field is nonzero. Cancelling
this factor gives

$$
\sum_{i\in J}\frac{a(r_i)}{|\mathrm{ArrowsTo}(r,r_i)|}
= d\,\frac{a(x)}{dm} = \frac{a(x)}{m}.
$$

This is exactly the summand of `weightedCard` at $s$.

## Change of coefficients

For any `IsFinite C`, apply the field homomorphism to the defining skeleton
sum. The identities `map_sum`, `map_div₀` and `map_natCast` preserve the sum,
division and the cast of each automorphism order. The numerator becomes the
value of `Weight.map` at the same representative. This argument uses Lean's
total division and works in every characteristic, even when the image of an
automorphism order is zero.
