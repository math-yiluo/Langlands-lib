# From the Kostant correction to the corrected Tits representative

`Langlands.Endoscopy.Tempered.KostantCorrectedWordStatement` compares
the **whole** correction for a regular Cartan point with the product
used in the splitting invariant. This is a derived compatibility in
the Kostant section argument of Kottwitz, *Transfer factors for Lie
algebras*, §§5.5–5.9, pp. 136–137, as used with the change of splitting
in AGIKMS, Appendix D, Lemma D.3.1, pp. 185–188.

Let $q$ be a split pinning for an affine group scheme over a field $K$.
The pinning $p$ replaces its simple root vectors by $c_a X_a$ for
integers $c_a$ invertible in $K$. Take `KostantRootMaps p c`, a
`RegularCartan p` point $z$, and any reduced word $L$ for $w$.
Write $z_\alpha=d\alpha(z)$ for the associated nonzero root values.
There exists a normalizer point $n$ which is a Tits representative
for $q,w$, acts on the character lattice by $w$, and satisfies
$$
\operatorname{correction}(z,w,L)=
\left(\prod_{\alpha>0,\ w^{-1}\alpha<0}
        \alpha^\vee(z_\alpha)\right)n
$$
after the torus inclusion and pullback of the right side along
`ringTestSelfIso K`. In Lean the product on the right is
`Splitting.torusPart q z.value w`. The equality involves the coroot
values themselves, with the torus element on the left of $n$. This is a
split calculation. No Galois action or existence of a rational Kostant
value is assumed or deduced.
