# The dual Levi quotient for the relative pinning comparison

The Weil term of the normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this construction. It is a derived change of group for the two lifts, with explicit root group hypotheses.

Let $g:X\to Y$ be the map on simply connected torus cocharacters from the Levi to the ambient group. The torus of the dual Levi in the ambient adjoint group $H$ is parametrized by $\operatorname{Hom}(Y,\mathbf C^\times)$ via `Z.ad`. `WeilTorus.DualRootGroups` takes generators of $X$ whose images are the weights of injectively parametrized root groups. It requires generation of $H$ by these groups and the torus, and that the centralizer of the torus lies in it. The proof needs only the conjugation law and injectivity on each parametrization.

`central_iff` tests a central torus element on parameter one in every root group. Injectivity forces each weight value to be one. Induction on the subgroup generated in $X$ gives triviality of restriction. Conversely, a character trivial on $X$ commutes with each root group by the weight law and with the torus by commutativity. Generation gives centrality. The centralizer hypothesis puts every central element in the torus, so `removed_eq_center` identifies the full center as the image of the kernel of restriction.

`LeviPinningSquare.dualQuotient` uses the square's actual cocharacter map and surjectivity on dual points over an algebraic closure. The center is normal and invariant under every automorphism, including the given twist. `WeilTorus.CoverQuotient.ofNormal` now supplies the quotient, with its Weil action, torus embedding and unchanged group for the two lifts. No choice of a lift of the twist to the smaller torus is needed.
