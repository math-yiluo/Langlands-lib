# From factor identities to the action on a Levi Whittaker functional

The operator in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10 p. 30, includes the pairing. Its direction in `GenericIntertwining.Lift.selfMap` is from the representation transported by the lift to the original representation. `LeviNormalizationStatement` gives a conditional comparison in that convention, motivated by the product calculation in Lemma 6.3.1, pp. 106–107, and the fixed inducing classes in §D.2, pp. 181–182.

Take a lift $w$ acting on the Levi $P.M$ with finite order there. The topological group isomorphism $\alpha$ identifies the Levi with a finite product of groups $H_i$ with product measure, and intertwines this action with the given factor automorphisms $\theta_i$. A factor can itself represent a whole cycle of GL blocks. For each fixed class $a$, $e_a$ identifies the inducing representation with the pullback of the external tensor of admissible irreducibles $\rho_{a,i}$. The external products are pairwise inequivalent. The map $A_a$ from `w.act` uses the inverse pullback on the source, so its underlying linear operator intertwines the original action with the forward automorphism.

Each factor test has a matched value. The hypotheses give three identities.

* The weighted sum of twisted traces for $A_a$ on the pullback of a pure test equals the product of the matched values.
* In the residual slot $r$, the value is the sum of the traces for $B_{a,r}$ with weights $c_a p_a$.
* In any other slot the value is the trace for $B_{a,i}$ for each $a$.

These are inputs about transfer and individual factors. In particular the first identity requires a product calculation on the endoscopic side of the defining identity. It does not prescribe any individual intertwiner. Transport through $\alpha$ and $e_a$ puts this comparison in the setting of `BlockExtensionStatement`. For $c_a\ne0$ the assertion is

$$
e_a A_a = p_a\left(\bigotimes_i B_{a,i}\right)e_a.
$$

For the Whittaker assertion the axis of each subgroup $N_i$ must be contained in the Levi subgroup $U$ of the datum, and the character must restrict to $\psi_i$ there. A nonzero functional for the Levi then implies genericity for each factor. If the residual operator $p_a B_{a,r}$ and each other $B_{a,i}$ preserve all corresponding Whittaker functionals, every Levi Whittaker functional $\omega$ satisfies $\omega\circ A_a=\omega$. Indeed, on pure tensors every one-variable restriction of $\omega e_a^{-1}$ is a factor Whittaker functional. A nonzero value on a pure tensor gives a nonzero restriction for every index. Applying the separate normalizations one index at a time suffices, with no assumption of factorization of $\omega$.
