# Equisingular limits of the real perturbation sums

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
define the weighted orbital integral \(J_{\tilde M}^{\tilde G}(\gamma,\omega,f)\)
twice in II.1.2, pp. 185–186. When \(\gamma\) is equisingular,
\(G_\gamma=M_\gamma\), the integral is taken directly over
\(G_\gamma(F)\backslash G(F)\), weighted by \(v_M\). For an arbitrary
\(\gamma\) it is the limit of Arthur's perturbation sum II.1.2(2), and MW note
that "dans le cas où \(M_\gamma=G_\gamma\), on retrouve celle donnée plus haut".
II.1.5(1), p. 194, replaces the coefficients of the sum by the modified ones,
and V.1.3, p. 474, uses this modification in the real case. The module
`EquisingularLimit` states that, at an equisingular real point, both sums
reduce to their term for the Levi space itself and converge to the direct
integral.

## Setting

Take a real Levi chart `D` of the twisted spaces, root and Levi data `R`, `a`,
and coordinates `X : RealJData D R a` for perturbing points of the Levi space.
Fix a character `w` of \(G(\mathbb R)\), a real point `p` of the Levi space,
and `he : Equisingular D (X.C p)`. Here `Equisingular` says that the Levi
embedding identifies the identity components of the algebraic centralizers of
`p` in the Levi and in the ambient group.

Write \(G_p\backslash G\) for `LeftQuotient (D.stabilizer (X.C p))`. This is
the quotient of \(G(\mathbb R)\) by the real points of the neutral Levi
centralizer. All the integrals below live on it. For a Haar measure `dg` on
\(G(\mathbb R)\) and a Haar measure `dh` on the neutral centralizer, \(\nu\) is
the quotient measure `((X.measures p).orbit dg dh).ν`. The definitions in
`OrbitalIntegral` give:

- `X.perturbedJ w p dg dh f H L`: the discriminant factor
  `realDiscriminantRoot θ (D.point (X.exp H * p))` times the integral of
  `X.density w p f H L` against \(\nu\). The density is the weighted orbit of
  `f` at the perturbed point \(\exp(H)p\), times the weight `X.quotientWeight p L`.
  Here `L` runs over `leviSpaces R a`, the spaces
  \(\mathfrak a_L\subseteq\mathfrak a_M\) of the Levi subgroups \(L\supseteq M\).
- `X.arthurSum` and `X.mwSum`: the sums over `L` of `perturbedJ`, with Arthur's
  coefficients (II.1.2(2)) and the modified coefficients (II.1.5(1)).
- `arthurJ` and `weightedJ`: the `limUnder` of the two sums along
  `regularApproach R a`. This filter is the neighbourhood filter of \(0\) in
  `a`, restricted to the heights off every wall of a nonzero restricted root.

`equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f` (module
`Equisingular`) is the direct integral: `realDiscriminantRoot θ (D.point p)`
times the integral of `equisingularDensity X.A volume (X.C p) w f` against
\(\nu\). That density is the weighted orbit of `f` at `p` times the convex-hull
weight `X.A.orbitWeight volume`.

## The hypothesis on roots

`EquisingularLimitStatement V X w p he` assumes
`(X.correction p).realRoots = ∅`. That is, no root in the data
`X.correction p` restricts to a nonzero form on the real split centre `B` of
the Levi centralizer. In MW this is the emptiness of
\(\Sigma_{\mathrm{ind}}(A_{M_\eta})\) in II.1.2(1) when \(G_\eta=M_\eta\). It
follows from equisingularity. Write \(\gamma=su\) with \(s\) semisimple and
\(u\) unipotent. If the connected centralizer \(M_s^0\) were a proper Levi
subgroup of \(G_s^0\), with unipotent radical Lie algebra
\(\mathfrak n\neq0\), then the unipotent operator \(\mathrm{Ad}(u)\) would fix
a nonzero vector of \(\mathfrak n\). So \(\dim G_\gamma>\dim M_\gamma\),
contrary to \(G_\gamma^0=M_\gamma^0\). Hence \(G_s^0=M_s^0\), and \(G_s^0\) has
no roots relative to \(A_{M_s}\).

`RealCorrection` takes its roots and split centre as coordinates. Nothing in
it ties them to the algebraic centralizer that `Equisingular` speaks about.
That is why the statement assumes this consequence instead of deriving it
from `he`.

## The statement

Assume `(X.correction p).realRoots = ∅`.

**Reduction (no further hypotheses).** For all Haar measures `dg`, `dh` and
every compact smooth test `f`:

1. `X.mwSum w p dg dh f = X.arthurSum w p dg dh f`, as functions of the height;
2. there is a Levi space `L` with `L.val = a` such that
   `X.mwSum w p dg dh f H = X.perturbedJ w p dg dh f H L` for every `H`;
3. `X.mwSum w p dg dh f 0 = equisingularJ … w f`.

The mathematical reason is as follows. With no real roots, both the original
and the modified vector systems are empty sums, so both are zero. Every factor
of both correction families is then \(\exp 0=1\), so the two families agree
and are identically \(1\). The coefficient `leviCorrection` of the family
\(1\) is \(1\) for \(L=a\): the only parabolic for the empty root system is the
trivial one, with empty chamber product \(1\). For \(L\neq a\) the roots of
\(L\) restrict to nonzero forms on `a`. The coefficient of the constant family
is then the volume of a point in a space of positive dimension, so it is
\(0\): the inverse chamber products over the chambers of these roots in `a`
sum to zero. At
`L = a` the weight `X.weight` uses the initial heights `X.A`, so
`X.quotientWeight p ⟨a, _⟩` is `X.A.orbitWeight volume`. At `H = 0`,
`X.exp 0 = 1` gives the unperturbed point `p`.

**Convergence.** Assume moreover that

- `w` is continuous as a map to \(\mathbb C\);
- every weight `X.quotientWeight p L` is measurable;
- `realDiscriminantRoot θ (D.point (X.exp H * p))` tends to
  `realDiscriminantRoot θ (D.point p)` along `regularApproach R a`;
- `PerturbedOrbitDomination X w p ν` holds for the quotient measure \(\nu\) of
  `dg` and `dh`.

Then for every compact smooth test `f`, writing
\(J=\) `equisingularJ … w f`:

4. for `H` near \(0\) in `regularApproach R a`, the density of every term is
   \(\nu\)-integrable, and so is the equisingular density at `p`;
5. `X.arthurSum w p dg dh f` and `X.mwSum w p dg dh f` both tend to \(J\)
   along `regularApproach R a`;
6. `arthurJ X w p dg dh f = J` and `weightedJ X w p dg dh f = J`.

Item 6 is the sentence of MW II.1.2 quoted above, for both Arthur's and the
modified limits.

## The convergence hypotheses

`PerturbedOrbitDomination X w p ν` asks that, for every compact set `K` of
\(G(\mathbb R)\), there is a single nonnegative \(\nu\)-integrable function
`F` on \(G_p\backslash G\) with the following property. For every height `H`
of the regular approach close to \(0\), every Levi space `L` and every `x` that
carries \(\exp(H)p\) into `K` by twisted conjugation,
\(|\omega(x)|\,|v_L(x)| \le F(G_p x)\). Then \(\|f\|_\infty F\) for
`K = tsupport f` dominates all the densities, and dominated convergence gives
items 4 and 5. The weighted orbit at \(\exp(H)p\) tends pointwise to the one
at `p`, because `X.exp` and the point maps are continuous.

Geometrically, near an equisingular point the perturbed points \(\exp(H)p\)
with `H` regular all have the same connected centralizer \(G_p^0=M_p^0\). The
bound is then
the uniform form of the convergence of the equisingular weighted orbital
integral, since the weights grow polynomially in the heights. The Library's
`RealParabolicHeights` and `RealJData` do not record these estimates, nor the
measurability of the heights, so the statement assumes both.

The discriminant hypothesis also holds geometrically. Write \(s\) for the
semisimple part of `p`. The semisimple part of the twisted adjoint action of
\(\exp(H)p\) is that of \(\exp(H)s\). For regular `H` near \(0\), its fixed
space is that of \(s\), namely \(\mathfrak g_s=\mathfrak m_s\). The moving
determinant is then a continuous function of `H`. `realDiscriminantRoot` is defined through the
Jordan semisimple part of the adjoint differential. That part is not
continuous in general, so the statement assumes the limit.

## Relation to the full Levi

`RealFullLimitStatement` (module `RealFullLimit`) treats \(\tilde M=\tilde G\).
There every point is equisingular and there are no nonzero restricted roots.
`EquisingularLimitStatement` covers a proper Levi space at an equisingular
point. Its sums still run over all of `leviSpaces R a`, and the root
hypothesis makes every term with `L ≠ a` vanish.

This file states the result and does not prove it.
