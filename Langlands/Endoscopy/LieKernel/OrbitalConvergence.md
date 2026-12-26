# Convergence and conjugation invariance of regular orbital integrals

This module proves the first two clauses of `OrbitalsStatement` for the normalized
regular semisimple orbital integrals `Kernel.J` of a Lie algebra kernel datum, together
with the general facts about orbit quotients that they use.

Throughout, $F$ is a nonarchimedean local field, $G$ an affine group scheme of finite
type over $F$, $\mathfrak g = $ `Space G` its rational Lie algebra with the adjoint action
of $G(F)$ = `rationalPoints G`, and for regular $X$ the integral
$$J(X,f) = |D(X)|_F^{1/2}\int_{G_X\backslash G(F)} f(g^{-1}\cdot X)\,d\nu_X(g),$$
where $G_X$ is the stabilizer of $X$ and $\nu_X$ the quotient measure supplied by
`P.measures`, compatible with the ambient Haar measure $dg$ and the torus measure $dt_X$.

## Convergence

- `isClosed_orbit_of_regular`: for connected reductive $G$ in characteristic zero, the
  $G(F)$-orbit of a regular point is closed. This is the Library theorem
  `Weighted.RationalLie.toralOrbitClosed` applied to the torus that represents the
  centralizer of $X$.
- `space_t2_locallyCompact`: $\mathfrak g$ with its module topology is Hausdorff and
  locally compact, through a linear coordinate isomorphism with $F^n$.
- `Kernel.converges`: `P.Converges`. Since the orbit is closed, the orbit map
  $G_X\backslash G(F)\to\mathfrak g$ is a closed embedding
  (`Weighted.RationalLie.closedOrbitEmbedding`), so the integrand of $J(X,f)$ is the
  pullback of a locally constant compactly supported function along it: a continuous
  function with compact support on the quotient, integrable for the regular measure
  $\nu_X$. No coherence of the measures is needed.

## Transport along orbit quotients

For any topological group $\Gamma$ acting on a set $X$, a point $x$ and $g\in\Gamma$:

- `orbitQuotientSmul g x` is the homeomorphism $\Gamma_x\backslash\Gamma\to
  \Gamma_{gx}\backslash\Gamma$, $\Gamma_x a\mapsto \Gamma_{gx}\, g a$; it is well defined
  because $\Gamma_{gx} = g\Gamma_x g^{-1}$.
- `orbitFunction_orbitQuotientSmul`: the orbit function of $g\cdot x$ composed with it
  is the orbit function of $x$, since $(ga)^{-1}g x = a^{-1}x$; hence
  `orbitalIntegral_map_orbitQuotientSmul`: for Borel measurable structures on the two
  quotients, the orbital integral at $g\cdot x$ for the pushed-forward measure equals
  the orbital integral at $x$.
- `isCompatible_map_orbitQuotientSmul`: for this lemma assume both stabilizers
  $\Gamma_x$ and $\Gamma_{gx}$ are closed in $\Gamma$, and use the Borel measurable
  structures on $\Gamma$ and on both quotients. Let $dg$ be a left invariant measure on
  $\Gamma$, and $\mu_H$ on $\Gamma_x$ and $\mu_K$ on $\Gamma_{gx}$ right invariant
  measures such that $\mu_K$ is the image of $\mu_H$ under $t\mapsto gtg^{-1}$ (stated
  as an equality of image measures on $\Gamma$). If $\nu$ is compatible with $dg$ and
  $\mu_H$, then the pushforward of $\nu$ is compatible with $dg$ and $\mu_K$.
  Compatibility alone does not give closedness, which the proof uses to make the
  inclusions of the stabilizers measurable embeddings; the homeomorphism and the two
  previous items need no closedness. The Weil formula follows from
  $\int_{\Gamma_{gx}} \phi(k\,g a)\,d\mu_K(k) = \int_{\Gamma_x}\phi(g\,t a)\,d\mu_H(t)$ and
  left invariance of $dg$; right invariance holds because left and right translations
  commute. The argument is the one of `BaseChange.isCompatible_map_twistedConj` for
  twisted centralizers, written for stabilizers of an action.

## Conjugation invariance

- `mem_elementCentralizer_smul`: for a rational point $g$, a section $y$ over any test
  scheme lies in the scheme centralizer of $\mathrm{Ad}(g)X$ exactly when
  $g^{-1} y g$ lies in the centralizer of $X$. On each affine test the tangent vector of
  $\mathrm{Ad}(g)X$ is the conjugate of that of $X$ by the constant point of $g$
  (`lieKernelConjugation_naturality`), and conjugation preserves commuting.
- `regular_smul`, `regular_smul_iff`: regularity is stable under rational conjugation.
  The discriminant is invariant (`Weighted.LeviDescentActual.lieDiscriminant_smul_rational`);
  if a maximal torus $t$ represents the centralizer of $X$, then $t$ followed by the inner
  automorphism of $g$ is a maximal torus (`IsMaximalTorus.comp_iso`) representing the
  centralizer of $\mathrm{Ad}(g)X$
  (`MaximalTorusParameterExistence.mem_range_comp_innerIso_iff` and the previous item).
- `sendsTorus_smul`: conjugation by $g$ sends the stabilizer of $X$ onto that of
  $\mathrm{Ad}(g)X$, so `CoherentMeasures` applies to the pair $(X, \mathrm{Ad}(g)X)$ and $g$.
- `Kernel.measures_smul_ν`: for coherent measures,
  $\nu_{\mathrm{Ad}(g)X}$ is the pushforward of $\nu_X$ by `orbitQuotientSmul g X`. Both
  are compatible with $dg$ and $dt_{\mathrm{Ad}(g)X}$, so they agree by uniqueness of
  compatible quotient measures (`IsCompatible.unique`).
- `Kernel.J_smul`: $J(\mathrm{Ad}(g)X, f) = J(X,f)$ for every $X$ and $f$. For regular $X$
  this combines the three previous items with invariance of the discriminant factor; for
  nonregular $X$ both sides are zero.

Up to the choice of quotient measure, $J(\cdot,f)$ on the regular elements of a Cartan
subalgebra is the function $\phi_f$ of Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups* (notes by S. DeBacker and P. J. Sally, Jr.),
University Lecture Series 16, AMS (1999), Part I, §1, p. 5, where the convergence of
the defining integral is taken as known. The proofs here are the standard ones and
use only the Library results named above.
