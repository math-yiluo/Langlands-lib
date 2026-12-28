# Independence of the rigid factor on a strongly regular matching pair

`rigidFactorIntrinsicIndependence` proves `RigidFactorIntrinsicIndependenceStatement`, the independence assertion of Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Proposition 5.6, for the pinned datum and strong match in `IntrinsicIndependenceStatement`. It assumes the stable-conjugacy law `IsRigidStableFactor` for the quasi-split factor $\Delta$.

Fix two witnesses for the same pair $(\gamma_H,\delta')$. Denote their intermediate rational points by $\delta_i$, their conjugators by $g_i$, their torus classes by $c_i$ and their transported refinements by $s_i$. Their values are
$$
\Delta(\gamma_H,\delta_i)\langle c_i,s_i\rangle^{-1}.
$$

The lemma `Intrinsic.between` in `IntrinsicCocycle` gives a stable conjugacy for the trivial twist from $\delta_2$ to $\delta_1$ by $g_0=g_1^{-1}g_2$. Its inverse conjugation transports the first centralizer to the second. `Intrinsic.centralizerG` reads off the full centralizer from the bijective point identification in each witness. On the endoscopic side `Intrinsic.centralizerH` uses the strong match. With the root correspondence from the pinned datum, `Intrinsic.compare` now identifies the two admissible isomorphisms under the resulting transport of tori.

The comparison $\varphi:S_1\to S_2$ respects the central subgroups and descends to their quotients. The lemmas of `IntrinsicRefinement` identify the refinement evaluations, giving $\langle\varphi_*c_1,s_2\rangle=\langle c_1,s_1\rangle$. Meanwhile `Intrinsic.changeClass` gives $c_2=\varphi_*c_1\cdot c_0$, where $c_0$ represents the invariant of the trivial-twist conjugacy in the second torus.

Keep the second witness's tori, admissible isomorphism and refinement, and use that conjugacy and $c_0$ to construct a factor value for the trivial twist at $(\gamma_H,\delta_1)$. The assumed law yields
$$
\Delta(\gamma_H,\delta_2)\langle c_0,s_2\rangle^{-1}
=\Delta(\gamma_H,\delta_1).
$$
Multiplicativity of the torus pairing splits the second witness's inverse pairing into the inverse pairing of $c_0$ and that of $\varphi_*c_1$. Substituting the two equalities proves equality of the values without dividing by $\Delta$.
