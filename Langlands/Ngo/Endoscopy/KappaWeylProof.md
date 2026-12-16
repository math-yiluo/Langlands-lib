# Splitting the extended Weyl stabilizer

`Langlands.Ngo.kappaWeylSplitting` proves
[`KappaWeylStatement`](Stabilizer.md). Let $H$ be the root datum selected by
$\kappa$, $S$ the stabilizer of $\kappa$ in the extended Weyl group, and $b$ a
base of $H$. Write $C_b$ for `KappaPi0 D κ b`, the subgroup of $S$ whose
restriction to $H$ preserves $b$. The proof works on the integral lattices
of the given root data, including when the selected root set is empty.

## Detecting the complement on dual roots

A root datum automorphism sending each simple root to a positive root sends
all positive roots to positive roots. Indeed, Mathlib's
`RootPairing.Base.IsPos.induction_on_add` starts with simple roots and adds
one simple root at a time. The weight map preserves the resulting sums.
Since the index permutation commutes with negation, it also sends negative
roots to negative roots.

Conversely, suppose the automorphism preserves positivity in both directions.
The preimage of a simple root is positive. In the addition step of the same
induction its image would be a sum of two positive roots, of height at least
two. A simple root has height one, so the preimage must be simple. Applying
this argument also to the inverse shows that the automorphism preserves the
simple support.

`mem_kappaPi0_iff` applies this equivalence to `flipAut` of the restriction
of $g\in S$. Duality keeps the simple indices and the index permutation.
The second clause of `IsKappaBase` identifies positivity for $b$ on the dual
side with ambient dual positivity at both the selected index and its image.
The latter index is given by the full `extendedAut` action of $g$.

## Weyl correction and unique factorization

For any automorphism $a$ of $H$, choose $w\in W_H$ such that the set
$$
  \{i\mid i>0,\ (wa)i>0\}
$$
is maximal under inclusion. Here $i>0$ means that its root is positive for
$b$. Such a set exists because the root index set is finite. Put $e=wa$.
If a simple root $j$ has negative preimage under $e$, then $j$ is absent
from the images of positive roots. The simple reflection $s_j$ preserves
all other positive roots by `RootPairing.Base.IsPos.reflectionPerm`.
Replacing $w$ by $s_jw$ therefore keeps every index in the set and adds
$-e^{-1}j$, whose new image is $j$. This contradicts maximality. Thus
$e^{-1}$ sends each simple root to a positive one, and both $e^{-1}$ and
$e$ preserve the base.

A Weyl element preserving $b$ is the identity. Its weight action belongs
to the linear reflection group by induction on the Weyl generators. Each
simple root maps into the positive cone, so
[`WeylCharacter.eq_one_of_forall_simple`](../../LinearAlgebra/SimpleReflectionWords.md)
makes this action trivial. Faithfulness of `RootPairing.Equiv.weightHom`
gives the equality of the full automorphisms.

Write $L$ for `kappaWeylLift` and $r$ for `restrictKappa`.
`restrictKappa_weylLift` proves $r(L(w))=w$ by comparing the weight maps
using `weylInclusion_weight`. To prove injectivity of `kappaProduct`, take
$(u,p)$ in its kernel. Then $L(u)=p^{-1}$ belongs to $C_b$, so $u$ preserves
$b$ and hence is the identity. The product equation now gives $p=1$.
For surjectivity, apply the correction above to $a=r(g)$ for $g\in S$.
Then $L(w)g\in C_b$, and the pair $(w^{-1}, L(w)g)$ maps to $g$.
This proves `kappaProduct_bijective` for every base $b$ of $H$.
