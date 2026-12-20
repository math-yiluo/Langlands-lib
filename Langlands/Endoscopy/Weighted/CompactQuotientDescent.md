# Fixed points in a finite quotient of a compact group

Let \(H\) be a compact Hausdorff first countable abelian topological group,
and \(Q\) an open subgroup of finite index. `PowerKernel p Q` expresses
openness and the condition
\[
  x\in Q \quad\Longleftrightarrow\quad
  x^{p^n}\longrightarrow 1 \quad (n\to\infty).
\]
The intended example is the positive subgroup of the maximal compact
subgroup of a local torus. The definition uses the same convergence
criterion as `torusPositive`.

Let \(\sigma\) be a continuous endomorphism of \(H\). It preserves \(Q\)
by continuity. `PowerKernel.lift_fixed` proves that every fixed coset
in \(H/Q\) has a fixed representative. The \(p\)-power map on the
quotient is injective, since shifting the sequence in the criterion by
one term preserves convergence. As the quotient is finite, each class
is periodic. Choose a period \(k>0\) of a fixed class \(xQ\). All
\(u_n=x^{p^{kn}}\) lie in \(xQ\), which is closed. A subsequence
converges to a point \(y\) there. As \(x^{-1}\sigma(x)\in Q\),
\[
  u_n^{-1}\sigma(u_n)=(x^{-1}\sigma(x))^{p^{kn}}\longrightarrow 1 .
\]
Continuity and uniqueness of limits give \(\sigma(y)=y\).

Suppose a homomorphism \(i:G\to H\) from an abelian group has image
the fixed points and \(P=i^{-1}(Q)\). The induced injection from \(G/P\)
onto the fixed classes is surjective by the lifting argument. If
\(\sigma^{\ell^r}=1\) for a prime \(\ell\), `PowerKernel.index_modEq`
applies `Equiv.Perm.card_fixedPoints_modEq` to the induced endomorphism
of the finite quotient. This gives
\[
  [H:Q]\equiv [G:P]\pmod\ell .
\]
The lifting argument only uses the convergence criterion, so the proof
requires no relation between \(p\) and \(\ell\).
