# Automorphic images and one spherical vector

`HeckeFormImageStatement` gives a criterion for using the automorphic and
spectral hypotheses in `HeckeSpectralLabels`. It concerns the ambient twisted
group. Arthur's *The Endoscopic Classification of Representations*, §§1.3–1.4,
pp. 20–28, identifies families agreeing at almost every place (p. 21)
and writes the parameter as an unordered block sum with multiplicities
in (1.4.1), p. 27. The unramified character in §3.3, (3.3.2), p. 139,
is $h\mapsto\widehat h(c^S)$. On p. 144, (3.3.11) reads
$$
 I_{\mathrm{disc},\psi}(\widetilde f)
 = I_{\mathrm{disc},t(\psi),c(\psi)}(\widetilde f).
$$
Formulas (3.3.12)–(3.3.13) specialize the invariant and stable terms for
the endoscopic groups, and (3.3.14)–(3.3.15) give the comparisons. The
criterion here is an internal step giving spectral inputs for this use of
the two labels via the test algebra of the adelic spectrum.

For each index $i$ with $d_i\ne0$, `Inputs` supplies a `Projection` from an
invariant subspace $Y$ of automorphic forms. Write $L$ for the linear map
defined on the ambient forms, $Z=Y\cap\ker L$ and $\pi$ for the representation
at $i$. Its image on $Y$ lies in the test-generated core of $\pi$. The kernel
in $Y$ is invariant. The finite translations intertwine on $Y$, as do the
archimedean translations coming from rational central elements. The integrated
tests preserve $L(W)$ for every invariant $W\subseteq Y$. Here invariance of
forms refers to the finite translations, the archimedean compact subgroup
and the enveloping algebra, as in `AutomorphicModel.Invariant`.

The vector input is a form $f\in Y$ with $Lf\ne0$, fixed modulo $Z$ outside
some finite level, with the prescribed double coset eigenvalues modulo $Z$
at almost every place. Its family comes with GL blocks in the sense of
`HeckeParameter.Fits`. An identification of infinitesimal characters is given
with the norm rule for highest weights and the weight rule for every linear
parameter with those blocks. The level and the vector may vary with $i$.

In `Projection.Eigen`, the compact subgroup $K_v$ has volume one. The sum
over a transversal of $K_v g K_v$ uses the eigenvalue `HeckeSpectrum.eval`
on the characteristic function of this double coset. `HeckeParameter.poly`
uses geometric Frobenius at $w$ with norm $q_w^{-1}$. A block of length $d$
contributes the product of the characteristic polynomials of $q_w^{-e}M_w$
for the cuspidal Frobenius matrix $M_w$ and $e=(d-1)/2-j$, $0\le j<d$.
For the archimedean label, `imaginaryInfinitesimalNorm` takes the imaginary
coordinates $a_{ji}$ of the shifted highest weight, one row per embedding
of $E$ in $\mathbb C$. With $D$ embeddings and $\bar a$ the common mean over
all $Dn$ entries, the size is
$$
 \left(D^{-1}\sum_{j,i}(a_{ji}-\bar a)^2\right)^{1/2}.
$$
This projects away the common split-centre direction before averaging the
squared norm over embeddings.

* `Projection.words` extends stability under integrated tests to the free
  algebra on the tests. If $W$ has a nonzero image, a single nonzero vector
  generates the simple core by irreducibility, so $L(W)$ is that whole core.
  In particular $L(Y)$ is the core. If $Z\subseteq W\subseteq Y$ is invariant
  and $W\ne Z$, subtracting a lift in $W$ from any element of $Y$ leaves an
  element of $Z$. This proves $W=Y$ and gives the actual simple interval
  `Projection.constituent` and its `CoreMap`.
* `agrees` compares the given eigenvalues with any spherical label of $\pi$
  realized by a family at a level containing the ramification set. At a common
  good place, `HeckeConstituent.eigen_mod` acts on the same $f$. Applying $L$
  and cancelling $Lf$ gives equality of the evaluations on every double coset.
  Separation then gives equality of the two classes of families. This
  argument compares almost all coordinates and does not infer equality at
  the exceptional places.
* `Inputs.data` chooses a nonzero coordinate of each nonzero pair vector.
  Transport of `Fits` gives the required blocks. Rigidity identifies these
  blocks with those of any parameter of the same class, giving the weight
  assertion at every occurring label. `Inputs.alignment` uses the central
  action on the resulting automorphic realization to obtain a continuous
  scalar character trivial on rational central elements.

The conclusion combines `HeckeTransferred.Alignment`,
`HeckeSpectralLabels.Data` and simplicity of each specified interval. The
ramification inclusion and agreement of the target spectra are hypotheses.
The analytic realizations and invariance above remain inputs from the trace
formula. The GL identification on one vector, rigidity, uniqueness of the
automorphic family over each parameter at fixed level, the cofinite
Frobenius cycle charts and the twist formula also remain explicit inputs.
