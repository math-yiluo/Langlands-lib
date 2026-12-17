# Transporting rational centralizers through inertia invariants

`Langlands.Ngo.Counting.InertiaTransportStatement` supplies a compatibility used by `LocalMassStatement` in the passage from rational conjugacy to the counting argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.5.1, 1.7 and 8.2.4–6 (pp. 14, 16 and 143–146).

Let $B$ act on $X$ compatibly with the action of $\Gamma$, with locally constant orbit maps for $\Gamma$ on $B$. Let $x\in X^\Gamma$. Suppose the stabilizer $B_x$ has an equivariant identification with a commutative group $A$ satisfying `TrivialOnInertia I A`. Thus each locally constant cocycle on $\Gamma$ with values in $A$ becomes a coboundary on $I$.

Let $G$ act on $Y$ and put $y=f(x)$ for $f:X^\Gamma\to Y$. Suppose $G_y$ is commutative. A homomorphism $J:B^I\to G$ restricts on $B^\Gamma$ to an isomorphism $E:B^\Gamma\simeq Q$ onto a subgroup of $G$. Assume that $u x=p$ if and only if $J(u)y=f(p)$ for $u\in B^I$ and $p\in X^\Gamma$.

Then a rational point $p$ belongs to the $B$-orbit of $x$ precisely when $f(p)$ belongs to the $J(B^I)$-orbit of $y$. In particular this detects membership in the smaller orbit inside the full $G$-orbit. The inverse of $E$ induces a homomorphism $\kappa:Q_y\to B_x$. For any $b\in B$ with $bx$ rational, any $g\in G$ with $gy=f(bx)$ and any $a\in Q_y$, if $d=b\kappa(a)b^{-1}$ belongs to $B^\Gamma$, then
\[
 E(d)=gag^{-1}.
\]

The reason is that $b$ can be changed on the right by a stabilizer element to become inertia-fixed. This preserves conjugation on $B_x$. Applying $J$ and using commutativity of $G_y$ makes the answer independent of the chosen transporter in $G$. In the local application $Q$ is the Frobenius-fixed subgroup. To obtain the whole orbit comparison in `LocalMassStatement` one must still show that each $f(p)$ in the $G$-orbit already lies in the $J(B^I)$-orbit.
