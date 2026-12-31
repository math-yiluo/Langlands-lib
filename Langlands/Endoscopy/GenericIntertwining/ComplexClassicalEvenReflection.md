# The middle reflection on complex even orthogonal principal series

`ComplexClassical.evenReflection` proves `EvenReflectionStatement m` from
`ComplexClassicalParameterCompatibility` for every natural number \(m\).
Let \(\theta\) exchange positions \(m\) and \(m+1\) in the zero-based
coordinates for the antidiagonal form on \(\mathbb C^{2m+2}\), and write
\(\tau(g)=\theta g\theta^{-1}\). For a tuple of unitary inducing characters,
the theorem gives a unitary equivalence
\[
  I(\chi_0,\ldots,\chi_m)\circ\tau
  \simeq I(\chi_0,\ldots,\chi_{m-1},\chi_m^{-1}).
\]
Here `evenPrincipalSeries` uses normalized induction and `reflectData`
implements inversion at the last index. For \(\mathrm{SO}_2(\mathbb C)\)
the tuple has just one entry.

## A unitary map in the compact picture

The proof first derives `induction_outer` for the transport of parabolic
pairs supplied by `SmoothModel.Component.Outer`. The map on smooth sections
is \(TF(x)=F(\tau x)\). The construction `translateByτ` in
`ArchimedeanOuter` transports the inducing representation along the Levi
map and the exponent along the split map. Its transformation law uses
invariance of \(\rho\), so it includes the normalization of induction.
Applying the reverse transport and using \(\tau^2=1\) gives surjectivity
on smooth sections.

The restriction of \(\tau\) to the maximal compact subgroup \(K\) is a
continuous group automorphism. It preserves Haar probability by uniqueness.
Thus composition gives a complex linear isometry on \(L^2(K)\) with
values in the inducing Hilbert space. It sends each restricted section to
the restriction of its translate, hence maps the closure of the first
space of restrictions into the second. The range of the resulting isometry
is closed by completeness and contains the dense space of translated
sections. This proves surjectivity. The intertwining identity on sections
follows from \(\tau(g^{-1}x)=\tau(g)^{-1}\tau(x)\) and extends by continuity.

## Preservation of the Borel

`evenReflect_eq_epsilonTwist` in `ArchimedeanComplexFullAssembly`
identifies the automorphism with the one in the orthogonal component
charts. To apply `Component.Realized.selfOuter`, the proof shows that the
reflection stabilizes the ambient parabolic Lie algebra. By
`ambient_specialFlag` this is the Lie algebra of the orthogonal flag with
the strictly increasing Borel labels.

Conjugating a matrix permutes both indices by the middle swap. It preserves
the diagonal Levi Lie algebra. For a strictly upper triangular matrix in
the orthogonal Lie algebra, the only entry that could move below the
diagonal is \(X_{m,m+1}\). The infinitesimal form equation gives
\(2X_{m,m+1}=0\). Hence conjugation preserves the nilradical too, and the
involution gives equality on each summand. `selfOuter` now supplies the
transport of this Borel pair, including the compact subgroup and \(\rho\).

## The inducing character and exponent

On the diagonal part of the Levi, the \((m,m+1)\) entry of
\(g^{\mathsf T}Jg=J\) gives \(g_{m,m}g_{m+1,m+1}=1\). On the split Lie
algebra the corresponding relation is \(X_{m+1,m+1}=-X_{m,m}\).
The middle swap fixes every earlier inducing coordinate. Comparing the
products in `evenInducing` term by term therefore inverts precisely the
last character. Comparing the sums \(\sum_i 2s_i X_{i,i}\) in
`evenExponent` negates precisely the last exponent. These are the two
parts of `reflectData`, so `induction_outer` gives the claimed equivalence
directly. The argument uses neither the local intertwining relation nor
packet classification.
