# Generic elements of the rational Lie algebra lie in a regular maximal torus

Module `Langlands.Endoscopy.LieKernel.RegularGeneric`, namespace
`Langlands.Endoscopy.LieKernel.RegularGeneric`.

Let $F$ be a field of characteristic zero, $G$ a connected reductive group over $F$ and
$\mathfrak g = \operatorname{Lie} G(F)$ its rational Lie algebra (`Space G`, the additive tangent
kernel with the Library's bracket). Let $r$ be the smallest dimension of a generalized zero
eigenspace $\mathfrak g_0(\operatorname{ad} y)$ for $y \in \mathfrak g$. In terms of
characteristic polynomials, $r$ is the smallest multiplicity of $0$ as a root of
$\det(T - \operatorname{ad} y)$. Then $D(x)$, the coefficient of $T^r$ in
$\det(T - \operatorname{ad} x)$, is a polynomial function of $x$ that is not identically zero.
The module shows that every $x$ with $D(x) \neq 0$ lies in $\operatorname{Lie} T(F)$ for a
maximal $F$-torus $T$, that $\operatorname{Lie} T(F)$ is both the kernel and the generalized zero
eigenspace of $\operatorname{ad} x$, and that $x$ has nonzero `lieDiscriminant`. When $F$ is a
nonarchimedean local field, $D(x) \neq 0$ holds almost everywhere for every additive Haar
measure.

The criterion $D(x)\neq0$ is Harish-Chandra's definition of regular elements of the Lie algebra
through the coefficient of $T^{\ell}$, $\ell$ the rank, in $\det(T-\operatorname{ad}x)$
(Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Lecture Notes in Math. 162,
1970, Part VI §1, p. 63). The Haar-null conclusion is not taken from the literature: it is the
polynomial argument of this module and of `Langlands.Analysis.Local.HaarPolynomialZeroSet` (the
zero set of a nonzero polynomial function is Haar-null). For background, A. Borel, *Linear
Algebraic Groups*, 2nd ed., §IV.12, proves the group analogue (the regular elements of $G$
contain a dense open set), and J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, §15.3, treats Cartan subalgebras as centralizers of regular semisimple elements in the
semisimple characteristic-zero case. The proof below uses the Library's results on maximal tori
instead of the theory of Cartan subalgebras.

## Linear algebra

Let $K$ be a field and $M$ a finite-dimensional $K$-vector space.

- `maxGenEigenspace_zero_le_ker`: if $\operatorname{im} f + \ker f = M$ for an endomorphism $f$,
  then $\ker f$ is the whole generalized zero eigenspace. *Proof.* By dimensions the sum is
  direct. If $f^{m+2} y = 0$, then $f^{m+1} y$ lies in $\operatorname{im} f \cap \ker f = 0$, and
  by induction $f y = 0$.
- `lieDiscriminant_ne_zero`: for $x$ in a finite-dimensional Lie algebra $L$ over $K$, if
  $\operatorname{ad} x$ kills its generalized zero eigenspace, then
  `Langlands.Endoscopy.Weighted.lieDiscriminant K x`, the determinant of the endomorphism of
  $L / \ker \operatorname{ad} x$ induced by $\operatorname{ad} x$, is nonzero. *Proof.* If
  $\operatorname{ad} x$ maps $y$ into $\ker \operatorname{ad} x$, then $(\operatorname{ad} x)^2 y = 0$,
  so $y$ lies in the generalized zero eigenspace, hence in the kernel. So the induced endomorphism
  is injective, hence invertible.
- `minTrailingDegree φ`, for a linear map $\varphi : V \to \operatorname{End}_K M$: the smallest
  natural trailing degree of the characteristic polynomials of the $\varphi(y)$.
  `minTrailingDegree_le` says that it is at most each of them.
  `exists_coeff_minTrailingDegree_ne_zero` says that the coefficient in that degree is nonzero for
  some $y$, namely one realizing the minimum (the trailing coefficient of a monic polynomial is
  nonzero). `finrank_maxGenEigenspace_eq` says that if the coefficient is nonzero at $y$, then
  the generalized zero eigenspace of $\varphi(y)$ has dimension exactly `minTrailingDegree φ`.
  `minTrailingDegree_le_finrank` says that the dimension is always at least that. Both use
  Mathlib's `LinearMap.finrank_maxGenEigenspace_zero_eq`: the dimension of the generalized zero
  eigenspace is the trailing degree of the characteristic polynomial.
- `adMinTrailingDegree K L` is `minTrailingDegree` of $\operatorname{ad} : L \to \operatorname{End}_K L$
  for a finite-dimensional Lie algebra $L$, the number $r$ above.
  `finrank_maxGenEigenspace_ad_eq`, `adMinTrailingDegree_le_finrank` and
  `exists_ad_coeff_adMinTrailingDegree_ne_zero` are the three facts above for $\varphi = \operatorname{ad}$.

## The adjoint endomorphism on the rational Lie algebra

Let $G$ be an affine group scheme of finite type over $F$.

- `adjointDifferentialFamily_coordinates` and `adjointDifferentialFamily_pow_coordinates`: in the
  Library's finite coordinates `c` of the Lie algebra, the adjoint differential
  `adjointDifferentialFamily c X` is $\operatorname{ad} X$ and its powers are the powers of
  $\operatorname{ad} X$. The first is `Langlands.GroupScheme.Lie.adjointDifferentialLieHom_apply_bracket`.
- `mem_elementCentralizerLie_iff` and `elementCentralizerLie_eq_ker`: the tangent Lie algebra
  `elementCentralizerLie G X` of the adjoint centralizer of $X$ is $\ker \operatorname{ad} X$. One
  direction is `mem_elementCentralizerLie_iff_adjointDifferential_self` with the bracket formula,
  the other is `Langlands.GroupScheme.Lie.mem_elementCentralizerLie_of_lie_eq_zero`.
- `elementCentralizerLie_semisimpleKernel_le` ($F$ perfect): the tangent centralizer of the
  semisimple Jordan component $X_s$ (`Langlands.GroupScheme.Lie.semisimpleKernel`) lies in the
  generalized zero eigenspace of $\operatorname{ad} X$. *Proof.* In coordinates,
  $\operatorname{ad} X_s$ is the semisimple part of $\operatorname{ad} X$
  (`adjointDifferentialFamily_semisimpleKernel`). Its kernel lies in the generalized zero
  eigenspace of $\operatorname{ad} X$, because on that kernel $\operatorname{ad} X$ agrees with its
  nilpotent part, which commutes with the semisimple part
  (`Langlands.LinearAlgebra.jordanSemisimplePart_properties`).

## Maximal tori

Now $F$ has characteristic zero and $G$ is connected reductive.

- `exists_maxGenEigenspace_eq_range`: for every maximal $F$-torus $j : T \to G$ there is
  $y \in \mathfrak g$ with $\mathfrak g_0(\operatorname{ad} y) = dj(\operatorname{Lie} T(F))$.
  *Proof.* `Langlands.GroupScheme.Lie.regularMaximalTorusSlice` gives a nonzero polynomial $p$ on
  the coordinate space of $dj(\operatorname{Lie} T(F))$. At every parameter $t$ with $p(t) \neq 0$,
  the slice element $y$ (`torusSliceElement`) has tangent centralizer exactly
  $dj(\operatorname{Lie} T(F))$, and the differential of $(g, s) \mapsto \operatorname{Ad}(g)(y) + s$
  is surjective (`IsRegularTorusSliceParameter`). A nonzero polynomial over an infinite field has
  a non-root. The surjectivity says
  $\mathfrak g = [\mathfrak g, y] + dj(\operatorname{Lie} T(F))$, and
  $dj(\operatorname{Lie} T(F)) = \ker \operatorname{ad} y$, so
  $\operatorname{im} \operatorname{ad} y + \ker \operatorname{ad} y = \mathfrak g$. Here the
  elements of $dj(\operatorname{Lie} T(F))$ commute with $y$ by
  `adjointDifferentialFamily_torusCentralizerMatrix`. Then `maxGenEigenspace_zero_le_ker` applies.
- `exists_maximalTorus_of_coeff_ne_zero`: if $D(x) \neq 0$, there is a maximal $F$-torus
  $j : T \to G$ with $x \in dj(\operatorname{Lie} T(F))$ and
  $\ker \operatorname{ad} x = \mathfrak g_0(\operatorname{ad} x) = dj(\operatorname{Lie} T(F))$.
  *Proof.* The semisimple Jordan component $x_s$ is semisimple
  (`isSemisimpleElement_semisimpleKernel`), so it is tangent to a maximal $F$-torus $T$
  (`Langlands.GroupScheme.Lie.exists_isMaximalTorus_forall_tangent_of_pairwise` with one element).
  As $T$ is commutative, $dj(\operatorname{Lie} T(F))$ centralizes $x_s$
  (`range_le_elementCentralizer_target`), so it lies in $\mathfrak g_0(\operatorname{ad} x)$ by
  `elementCentralizerLie_semisimpleKernel_le`. Since $D(x) \neq 0$, this generalized eigenspace has
  the minimal dimension $r$. It is at most $\dim \mathfrak g_0(\operatorname{ad} y)$ for the $y$ of
  `exists_maxGenEigenspace_eq_range`, which is $\dim dj(\operatorname{Lie} T(F))$. So
  $dj(\operatorname{Lie} T(F)) = \mathfrak g_0(\operatorname{ad} x)$. This space contains $x$, which
  centralizes $x_s$ (`mem_elementCentralizerLie_semisimpleKernel`). Write $x = dj(v)$. Again by
  commutativity, $dj(\operatorname{Lie} T(F)) \subseteq \ker \operatorname{ad} x$, and
  $\ker \operatorname{ad} x \subseteq \mathfrak g_0(\operatorname{ad} x)$ always holds.

## Almost everywhere

Let $F$ be a nonarchimedean local field, with the module topology and Borel σ-algebra on
$\mathfrak g$ given by the scoped instances `Langlands.Endoscopy.LieKernel.Instances`.

- `ae_coeff_adMinTrailingDegree_ne_zero`: for every additive Haar measure $dX$ on $\mathfrak g$,
  $D(x) \neq 0$ for almost every $x$. This is `Langlands.Analysis.ae_charpoly_coeff_ne_zero`
  (module `Langlands.Analysis.Local.HaarPolynomialZeroSet`) for $\varphi = \operatorname{ad}$ in
  degree $r$, with `exists_ad_coeff_adMinTrailingDegree_ne_zero`.
- `ae_exists_maximalTorus` ($F$ of characteristic zero, $G$ connected reductive): for every
  additive Haar measure, almost every $x$ has $\operatorname{lieDiscriminant}(x) \neq 0$ and lies
  in $dj(\operatorname{Lie} T(F))$ for a maximal $F$-torus $j : T \to G$ with
  `elementCentralizerLie G x = dj(Lie T(F))`. This combines the two previous items with
  `lieDiscriminant_ne_zero`.

The module does not show that the group centralizer of such an $x$ is represented by $T$, which
is the remaining part of `Langlands.Endoscopy.LieKernel.Regular`.
