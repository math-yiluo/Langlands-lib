# Regular coefficients with the Fourier transform of the orbital kernel

AGIKMS, Appendix D.4, pp. 188–189, compares the regular terms of local
character expansions. `KernelGermCoefficientsStatement` is a derived
compatibility result for doing this with the Fourier transform in the
orbital kernel and with specified Whittaker characters.

Use the setting of `RationalGermSlices`, with rational group \(G(F)\),
matrix subgroup \(H\), group and Lie coordinates \(b,L\), charts \(u,e\),
forms \(B,\beta\), regular nilpotent predicate \(R\), orbit dimension
\(d_0\) and field \(K/F\) for stable conjugacy. Fix a nontrivial unitary
additive character \(\psi\) of the complete nonarchimedean local field
\(F\) of characteristic zero. A relation \(W(y,V,\xi)\) specifies the
allowed characters of matrix subgroups at \(y\).

Assume `RationalGermSlices` and `RegularMatrixTests`. The latter requires,
for every realization of the commutator by linear maps \(d(y)\), that
each \(y\) satisfying \(R\) be nilpotent with \(d(y)\) of rank \(d_0\).
For each such \(y\) there must be a pair \(V,\xi\) satisfying \(W\)
with a polar filtration for all group and Lie Haar measures.

`KernelGermCoefficients` applies when \(G\) is connected reductive, with
the topology and Borel hypotheses in the definition. Start with a
two-sided Haar measure \(dg\), a Lie Haar measure \(dy\) and a character
germ \(D\) at one in the chart \(u\), with \(u(0)=1\). Use the Fourier
transform of \(\psi,B,dy\). Assume square homogeneity of the regular
and lower distributions, the orbit fiber property, regular representatives
\(Y_r\) with \(R(LY_r)\), and regular dimension \(d_0\).

There are positive scalars \(c,l,a_r\) and a kernel \(P\) with pairing
\(B\), two-sided Haar measure \(c\,dg\) and self-dual Lie measure
\(l\,dy\). The last measure pushes forward by \(L\) to the self-dual
measure for \(\psi,\beta\). The centralizer Haar measures give volume
one to their largest compact open subgroups. In the new expansion,

\[
 D'_r=a_r D_r,\qquad
 C'_{jr}=\frac{c}{l a_r} C_{jr},\qquad
 C'_{j,\mathrm{lower}}=\frac{c}{l} C_{j,\mathrm{lower}}.
\]

The lower distributions are unchanged. This expansion uses `P.hat`,
the kernel's Fourier transform. The new regular distributions have the
same square homogeneity, and `StableRowSlices` holds with these data.
For every \(r\) there is a pair \(V,\xi\) allowed by \(W(LY_r,V,\xi)\).
Pull it back by \(b\) to \(U,\chi\). If each representation in the
family has Whittaker multiplicity at most one for \(U,\chi\), its
coefficient at \(r\) equals the indicator of a nonzero Whittaker space.
