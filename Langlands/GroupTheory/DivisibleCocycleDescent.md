# Fixed two-factor decompositions under a finite group with divisible overlap

## Statement

`Langlands.GroupTheory.exists_fixed_factors_of_divisible`. Let \(\Gamma\) be a
finite group of order \(N\) acting on a group \(G\) by automorphisms,
given as a map `act : Γ → MulAut G` with
\(\mathrm{act}(\sigma\tau)(x)=\mathrm{act}(\sigma)(\mathrm{act}(\tau)(x))\).
Let \(U,V\le G\) be subgroups stable under every \(\mathrm{act}(\sigma)\), and
suppose that \(M=U\cap V\) is commutative, that every element of \(M\) is the
\(N\)-th power of an element of \(M\), and that \(M\) has no nontrivial
element of order dividing \(N\). If \(u\in U\), \(v\in V\) and the product
\(uv\) is fixed by \(\Gamma\), then there are \(u_0\in U\) and \(v_0\in V\),
both fixed by \(\Gamma\), with \(u_0v_0=uv\).

## Proof

Write \(\sigma x\) for \(\mathrm{act}(\sigma)(x)\) and put
\(c_\sigma=u^{-1}\,\sigma u\in U\). Since \(uv\) is fixed,
\(\sigma v=c_\sigma^{-1}v\), so \(c_\sigma=v\,(\sigma v)^{-1}\in V\), hence
\(c_\sigma\in M\). The map \(\sigma\mapsto c_\sigma\) is a 1-cocycle:
\(c_{\sigma\tau}=c_\sigma\,\sigma(c_\tau)\). In the commutative group \(M\)
(with the restricted action) put \(P=\prod_{\tau\in\Gamma}c_\tau\).
Reindexing the product by \(\tau\mapsto\sigma\tau\) gives
\(\sigma P=c_\sigma^{-N}P\). Choose \(m\in M\) with \(m^N=P\). Then
\((c_\sigma\,\sigma m\,m^{-1})^N=c_\sigma^N\,\sigma P\,P^{-1}=1\), so
\(c_\sigma\,\sigma m=m\) because \(M\) has no \(N\)-torsion. Put
\(u_0=um\in U\) and \(v_0=m^{-1}v\in V\). Then \(u_0v_0=uv\),
\(\sigma u_0=u\,c_\sigma\,\sigma m=um=u_0\), and
\(\sigma v_0=(\sigma m)^{-1}c_\sigma^{-1}v=m^{-1}v=v_0\).

## Sources

The argument is the degree-one case of the fact that the Tate cohomology
groups \(\hat H^q(\Gamma,A)\) of a finite group of order \(N\) are
annihilated by \(N\) for every \(q\) (Serre, *Local Fields*, Graduate Texts
in Mathematics 67, Springer, 1979, Chapter VIII, §2, Proposition 4 and
Corollary 1). In degree one Tate cohomology agrees with ordinary cohomology
(loc. cit., Chapter VIII, §1), so \(N\) annihilates \(H^1(\Gamma,M)\) for
the commutative group \(M\); since \(M\) is uniquely \(N\)-divisible, this
group is zero. The averaging above makes this explicit for the cocycle
\(c\) with values in \(M\): the averaged element \(m\) trivializes \(c\).
