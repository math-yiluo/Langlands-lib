# Character traces for finite type schemes

`FiniteTypeTraceStatement` gives a conditional form of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §8.1, pp. 136–140, especially
Proposition 8.1.6. Let a commutative group scheme \(G\) act on \(X\),
both of finite type over a finite field \(k\), with \(\ell\) invertible
in \(k\). The scheme \(X\) need not be separated. Take a
`CompactExtension` \(D\) with comparison on separated schemes and
equivariant localization as specified in `Localization`. The statement
does not construct \(D\).

Write \(c:G(\bar k)\to\pi_0(G_{\bar k})\) for the projection and
\(\sigma\) for geometric Frobenius. For an invariant component character
\(\chi\) over \(\overline{\mathbf Q}_\ell\), `D.characterSpace` for
\(\chi\circ c\) is the intersection in \(D.H(X,i)\) of the eigenspaces
of the pullbacks by \(p\) with eigenvalues \(\chi(c(p))\), over all
geometric group points \(p\). `D.IsCharacterFrobenius` requires the
automorphisms \(F_i\) of these spaces to restrict \(D.F(X,i)\).

* For each \(n>0\), `DegreeTwists` is finite in the groupoid sense.
  Its objects satisfy \(p\sigma^n x=x\). One family \(F_i\) works for
  every \(n\) for a fixed \(\chi\), with
  \[
  |(\ker c)^{\sigma^n}|
  \sum_{[(x,p)]}\frac{\chi(c(p))}{|\operatorname{Aut}(x,p)|}
  = \sum_i (-1)^i\operatorname{Tr}(F_i^n).
  \]
* The groupoid of fppf sheaf torsors with equivariant map to \(X\)
  is finite. The discrete Galois module \(G(\bar k)\) is smooth.
  `IsTorsorClass` supplies the class of each object in continuous
  \(H^1(k,G(\bar k))\), computed from any geometric section \(s\)
  by \(z(g)g(s)=s\). Each character of this cohomology group admits a
  component lift \(\chi\) as in `IsComponentLift`. The quotient
  cardinality weighted by that cohomology character, multiplied by
  \(|G^0(k)|\), equals the alternating trace for \(\chi\) at \(n=1\).

The reduction is to use `LocalizationStatement` for all fixed twists and
the component action. Averaging over components and applying the character
projector gives the first formula as in `DegreeSchemeStatement`.
Transport through the equivalence with twists in degree one gives the
second formula as in `QuotientTraceStatement`.
