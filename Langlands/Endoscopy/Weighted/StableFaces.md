# Stable splitting for one pair of Levi cuts

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), uses the stable coefficient
in (16.2.3). This module proves the corresponding reconstruction identity
for a single pair, with the common real determinant factored out.

In `CentralProjection.CorootSystem` write $Z_R$ for the fixed centre of a
root subsystem $R$ containing the initial Levi roots $M$. `LeviFace`
consists of a root set $A$ containing $M$ and a reference subgroup
$Z_A^0\le Z_A$. At $R$ take the cut $R\cap A$. It is `Present` when
$[Z_{R\cap A}:Z_A^0]$ is finite. Write $f_A(R)$ for $f(R\cap A)$ in
this case and zero otherwise. These conventions track ellipticity when a
sum is indexed by the Levi subgroups of a larger group.

`cut_child` projects the trivial-datum lift from $R$ to $R\cap A$ and
proves that taking the child commutes with the cut. The proof uses one
representative for both lift classes. Relative index multiplicativity
then shows that presence at the child is equivalent to presence at $R$
and ellipticity of the projected parameter. In particular absence persists
at every child.

Assume, whenever both cuts are present at $R$, that their fixed centres
have product $Z_M$ and that the intersection has finite index over $Z_R$.
For $f,g$ on the nodes put

$$T(R)=[Z_{R\cap A}\cap Z_{R\cap B}:Z_R]^{-1} f_A(R)g_B(R),$$

using the zero convention for infinite index. Writing $E$ for the full
trivial-datum expansion `reconstruct`, `reconstruct_term` proves

$$E(T)(R)=(Ef)_A(R)(Eg)_B(R).$$

When both cuts are present, their induced centres are larger and still
lie in $Z_M$, so their product is again $Z_M$. This verifies the product
hypothesis of `EndoscopicLifts.SplitPair`. The compatibility of cuts and
children identifies $T$ at each child with `SplitPair.term`, so the
factorization theorem applies. When a cut is absent, both sides vanish.
