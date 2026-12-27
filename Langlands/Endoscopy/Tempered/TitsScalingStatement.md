# Tits representatives under a Weyl-invariant change of pinning

`TitsScalingStatement` is the reduced-word calculation in the rescaling
argument of AGIKMS, Appendix D.3, proof of Lemma D.3.1. It extends the
simple coroot multiplier to the inversion set in the Langlands–Shelstad
torus product.

Let $p$ be a split pinning of an affine group scheme over a field $K$ of
characteristic zero. There is a canonical Tits section $n$ in the sense
of `IsCanonicalTitsSection`, with the prescribed Weyl action. Its values
are precisely the representatives satisfying `IsTitsElement` for $p$.
Suppose the root scalars $b_\alpha\in K^\times$ are invariant under the
Weyl group and $q$ has the same based root datum and torus inclusion with
simple vectors $b_\alpha X_\alpha$. Then `IsTitsElement` for $q$ and $w$
singles out the element
$$
\left(\prod_{\alpha>0,\ w^{-1}\alpha<0}\alpha^\vee(b_\alpha)\right)n(w)
$$
in the group of $K$-points. This is `Splitting.corrected` with coefficients
$b$. The assertion concerns the geometric representatives before taking
any Galois cohomology classes.
