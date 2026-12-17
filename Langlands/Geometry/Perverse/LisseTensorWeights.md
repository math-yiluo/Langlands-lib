# Weights with a pure lisse factor

Let $X$ be locally of finite type over a finite field of characteristic
prime to $\ell$ and fix $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$.
For a lisse Weil sheaf $L$ punctually pure of real weight $v$,
`Langlands.Geometry.Perverse.LisseTensorWeightsStatement` asserts the
punctual purity of the lisse dual $L^\vee$ of weight $-v$. If $K$ is a
bounded constructible Weil complex mixed of weights at most $w$, then
$$
 L\otimes K \in D_{\le w+v},\qquad
 R\mathcal Hom(L,K)\in D_{\le w-v}.
$$
Here $D_{\le a}$ denotes the upper weight bound of
[WeilWeights](WeilWeights.md), including the degree correction on ordinary
cohomology sheaves. The internal Hom conclusion gives a Weil complex with
the stated bound and an isomorphism of its underlying derived object with
the ambient derived internal Hom out of $L$ placed in degree zero.

This is the lisse case of tensor stability in Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §§5.1.13–14,
particularly 5.1.14(ii). Purity uses the eigenvalue norms for the chosen
embedding. The assertion concerning internal Hom follows here by applying
tensor stability to $L^\vee$, since $L$ is locally free of finite rank.
It does not assert such an upper bound for arbitrary first inputs.
