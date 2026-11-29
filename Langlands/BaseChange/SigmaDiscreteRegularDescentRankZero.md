# Regular σ-descent in rank zero

This module proves the conclusion of
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement` for \(n = 0\).
The case needs its own argument. \(\mathrm{GL}_0\) of any ring is the
trivial group, but the hypotheses do not become vacuous there: the
predicate `IsRegularSigmaLift` still asks for a nonzero constant and a
distributional identity for all Haar measures and all concordant tests.

## One-point groups

Let \(G\) be a topological group with one element.

- `integral_eq_measureReal_univ_mul_of_subsingleton`: on a one-point
  measurable space \(X\), for every measure \(\mu\), every
  \(g : X \to \mathbb{C}\) and any point \(x\),
  `∫ y, g y ∂μ = (μ.real Set.univ : ℂ) * g x`: the integral is the
  complex coercion of the real mass \(\mu_{\mathbb{R}}(X)\) times
  \(g(x)\). The real mass is the usual total mass when \(\mu\) is finite.
  When \(\mu(X) = \infty\) both sides are \(0\): the real mass is \(0\) by
  convention, and a nonzero constant is not integrable, so its Bochner
  integral is \(0\).

Below, for a finite measure \(\mu\), \(\mu(G)\) denotes the real total
mass `μ.real Set.univ`, viewed in \(\mathbb{C}\).
- `isHaarMeasure_dirac_one_of_subsingleton` and
  `isMulRightInvariant_dirac_one_of_subsingleton`: the point mass
  \(\delta_1\) is a Haar measure and is right invariant.
- `isCompatible_map_mk_of_subsingleton`: for a subgroup \(H\) and a finite
  nonzero measure \(\mu_G\) on \(G\), the image of \(\mu_G\) on the coset
  space \(H\backslash G\) is a quotient measure compatible with \(\mu_G\)
  and \(\delta_1\) on \(H\), in the sense of
  `Langlands.QuotientIntegration.IsCompatible`. Each of its conditions
  reduces to the integral formula above: the coset space is a point and
  every function on it is constant.
- `integratedAction_eq_smul_id_of_subsingleton`: for a finite measure
  \(\mu\), the integrated action of a test function \(f\) on a smooth
  representation is \(\mu(G)\,f(1)\) times the identity. The proof applies
  `Hecke.integratedAction_eq_sum_of_presentation` to the one-piece
  presentation of \(f\) on \(G\) itself.
- `finiteDimensional_of_isAdmissible_of_subsingleton`: an admissible
  representation of \(G\) is finite-dimensional, because the open subgroup
  \(\top\) fixes every vector.
- `distribution_eq_of_subsingleton`: for a finite left-invariant measure
  and an admissible representation on \(V\), the character distribution
  is \(f \mapsto \mu(G)\,f(1)\,\dim V\). The proof computes the
  finite-rank trace with `FiniteRankEnd.trace_eq_ambient` and
  `LinearMap.trace_id`.

## Concordance in rank zero

`measureReal_univ_mul_eq_of_areConcordant_zero`: let \(\mu_F, \mu_E\) be
finite nonzero measures on \(\mathrm{GL}_0(F)\) and \(\mathrm{GL}_0(E)\). If
\(\varphi\) and \(f\) are concordant (`AreConcordant σ l μF μE φ f`), then
\[
  \mu_E(\mathrm{GL}_0(E))\,\varphi(1) = \mu_F(\mathrm{GL}_0(F))\,f(1).
\]
The proof applies concordance at the pair \((\delta, \gamma) = (1, 1)\).
The element \(1\) is regular semisimple, because its characteristic
polynomial is \(1\) (`Matrix.charpoly_isEmpty`), which is separable, and
\(1\) is a norm of \(1\). The proof takes \(\delta_1\) on both centralizers,
which are associated (`IsAssociatedMeasure`) with \(x = 1\), and the image
measures on the two coset spaces, which are compatible by
`isCompatible_map_mk_of_subsingleton`. The σ-orbital integral of
\(\varphi\) at \(1\) is then \(\mu_E(\mathrm{GL}_0(E))\,\varphi(1)\), and
the orbital integral of \(f\) at \(1\) is
\(\mu_F(\mathrm{GL}_0(F))\,f(1)\).

## Regular σ-descent to the trivial representation

- `SigmaIntertwiner.rankZeroRefl σ ρ`: on \(\mathrm{GL}_0(E)\) we have
  \(g^\sigma = g\), so the identity of \(W\) is a σ-intertwiner of every
  representation \(\rho\).
- `isAdmissible_trivial_zero`, `isIrreducible_trivial_zero` and
  `isSquareIntegrable_trivial_zero`: the trivial representation of
  \(\mathrm{GL}_0(F)\) on \(\mathbb{C}\) is admissible, irreducible and
  square-integrable modulo the center. For the last, the central quotient
  is a point, so with the trivial central character every matrix
  coefficient is constant, and a constant is in \(L^2\) of the finite Haar
  measure. The last statement assumes that \(F\) is a nonarchimedean local
  field.
- `isRegularSigmaLift_trivial_zero`: for an irreducible admissible
  representation \(\rho\) of \(\mathrm{GL}_0(E)\) on \(W\), \(\rho\), with
  the identity σ-intertwiner `SigmaIntertwiner.rankZeroRefl σ ρ`, is a
  regular σ-lift of the trivial representation of \(\mathrm{GL}_0(F)\) on
  \(\mathbb{C}\), with constant \(c = \dim W\). Irreducibility makes
  \(W\) nonzero, and admissibility makes it finite-dimensional, so
  \(c \ne 0\). A Haar measure on a
  one-point group is finite and nonzero. The twisted distribution for the
  identity intertwiner is the character (`twistedDistribution_one`), and
  the identity follows from the two lemmas above:
  \(\mu_E(\mathrm{GL}_0(E))\,\varphi(1)\,\dim W
  = \dim W \cdot \mu_F(\mathrm{GL}_0(F))\,f(1)\).
  The support and determinant hypotheses of `IsRegularSigmaLift` are not
  used.
- `exists_isRegularSigmaLift_zero`: for a nonarchimedean local field
  \(F\), every irreducible admissible representation \(\rho\) of
  \(\mathrm{GL}_0(E)\) and every σ-intertwiner \(A\) of \(\rho\) admit an
  irreducible admissible square-integrable representation \(\pi\) of
  \(\mathrm{GL}_0(F)\), on a space in any prescribed universe, and a
  constant \(c\) with `IsRegularSigmaLift σ l π hπ ρ hρ A c`, that is,
  \(\rho\), with \(A\), is a regular σ-lift of \(\pi\). The space is
  `ULift ℂ`, with the universe lift of the trivial representation
  (`universeLiftEquiv`). The constant for \(A\) comes from
  `IsRegularSigmaLift.exists_of_isIrreducible`.

## Origin

Henniart–Lemaire (2011), II.6.16–II.6.17, and Arthur–Clozel (1989),
Ch. 1, §6.3, treat \(n \ge 1\). The rank-zero computation is an internal
degenerate case, needed because the Library's statement quantifies over
all \(n \in \mathbb{N}\).
