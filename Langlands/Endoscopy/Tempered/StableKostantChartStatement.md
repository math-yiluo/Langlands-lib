# A rational slice point in a Galois-stable geometric orbit

`Langlands.Endoscopy.Tempered.StableKostantChartStatement` is a derived
geometric input for the regular nilpotent comparison in AGIKMS,
arXiv:2410.13504v3, Appendix D.4, pp. 188–189. The comparison uses a
rational orbit singled out by a pinning. The statement constructs the
chart and slice point used to locate this orbit by contraction.

Let $K/F$ be Galois with $K$ separably closed and $M/F$ affine and locally
of finite type. Fix Galois pinning data $P$ for $M$ over $K$ with affine
torus, preserved by each element of the Galois group. Assume good
characteristic for the corresponding root base. Write $e$ for the
identification of the Lie algebra of $M_K$ with the Lie kernel of $M$
at $K$. Take a regular Cartan vector $H$ in the pinned model. Assume
that for each $\sigma\in\operatorname{Gal}(K/F)$, some $g\in M(K)$
carries $eH$ to $\sigma(eH)$ under the adjoint action.

The inverse base change identifications on the group and Lie algebra
then give a `Weighted.KostantChart` for this Cartan vector. There exists
a unique rational Lie element $y$ whose extension in this chart lies on
the pinned Kostant slice with the characteristic of $H$ and whose
extension in the original model is carried to $eH$ by some $g\in M(K)$.
The transporter is existential. No choice of an unramified parameter or
of Levi coordinates occurs in the orbit hypothesis.
