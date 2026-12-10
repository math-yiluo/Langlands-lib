# The parabolic inducing subgroup on the zero group

Let \(P=MAN\) be the Langlands decomposition of a parabolic subgroup of a
linear real reductive group \(G\). Write \(G_0={}^{0}G\), the subgroup on
which all continuous real characters square to \(1\), and
\(L_0=MA\cap G_0\). The module uses the parabolic decomposition in
Wallach, *Real Reductive Groups I* (1988), §§2.2.2 and 2.2.6–2.2.7.

`ParabolicPair.character_eq_one_of_mem_nilradicalSubgroup` uses the
contraction of \(N\) by negative powers of the exponential of a regular
element of \(\mathfrak a\). A continuous character has the same value
on all conjugates of an element of \(N\). Applying it to the contracting
sequence gives the limit \(1\), proving that \(N\subseteq G_0\).

`ParabolicPair.leviSlice` and `ParabolicPair.inducingSlice` are the closed
subgroups \(L_0\) and \(MAN\cap G_0\) of \(G_0\). The homeomorphism
`ParabolicPair.inducingSliceHomeomorph` sends \((z,n)\in L_0\times N\) to \(zn\).
Its inverse uses the continuous Levi projection \(s\mapsto z\) from
`InductionExtension` and the nilradical component \(z^{-1}s\). Since
\(z^{-1}s\in N\), a point \(s\in G_0\) has \(z\in G_0\).

Finally, `ParabolicPair.exists_eq_compact_mul_leviSlice_mul_nilradical`
restricts the parabolic factorization to \(G_0=K L_0 N\). For \(g=ks\in G_0\),
the compact factor \(k\) lies in \(G_0\), so \(s\in MAN\cap G_0\) and
the restricted homeomorphism supplies its two factors.
