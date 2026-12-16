# Relative log volumes of projections

Let $V=A^I$ for a finite set $I$ and a second countable, locally compact, pseudometrizable topological abelian group $A$. Take additive Haar measure $\mu$ on $V$. The sets called `Box` here are arbitrary nonempty compact open sets. Write $[X,Y]_s$ for the product of the projection of $X$ on $s\subset I$ with that of $Y$ on its complement. Define

$$H_s(X,Y)=\log\mu([X,Y]_s)-\log\mu(Y).$$

This construction gives heights for lattices in local vector spaces without choosing separate measures for each projection. In particular, when $Y$ is a product of its projections along $s$, the difference compares the volumes on $s$ relative to the same complementary factor.

* `relative_map` proves invariance under simultaneous application of a continuous additive automorphism commuting with the coordinate cut. The Haar scaling factor cancels.
* `relative_split` gives $H_t(X,Y)=H_{t\cap s}(X,Y)+H_{t\setminus s}(X,Y)$ if both sets split along $s$.
* `relative_trans` gives $H_s(X,Z)=H_s(X,Y)+H_s(Y,Z)$ if $Y$ splits along $s$.

For the last two formulas, exchange the complementary coordinates between two copies of $V$. This continuous additive involution preserves product Haar measure since its positive scaling factor squares to one. For sets $U,W$ split along $s$ it takes $U\times W$ to $[U,W]_s\times[W,U]_s$. Apply the resulting product formula first to $[X,Y]_t,Y$, then to $[X,Z]_s,Y$. Compactness, openness and nonemptiness ensure that all logarithms are taken at finite positive volumes.
