# Constructing an adjoint of the normalized parabolic average

`LeviAdjointConstructionStatement` is a derived criterion for the induction
pairing in Arthur, *A stable trace formula I. General expansions*, §1 (1.4),
(1.7) and §2, pp. 30–34. It separates the measured rational unipotent
rows, where the averaging formula supplies the distributions, from all
other basis indices.

Assume the statements on matching parts, orbital pullback, the radical
scale test, adjoint measures, radical detection and support, conjugacy
measures, orbital expansion, parabolic conjugacy measures and interpolation.
Fix an induction $I$, finite target and source unipotent series $P,Q$,
integration data $D$ and the radical cells statement. Assume unipotent
representatives in the target, smooth approximation in the Levi and
smoothness and compact support modulo the centre of every Levi test.
Let $C$ be a linear map of tests representing the normalized average on
all source components. Write $m_y$ and $n_b$ for the orbital basis indices
of $Q$ and $P$, respectively, and $O_y^M,O_b^G$ for their measured
orbital integrals.

Consider the following condition. For each source basis index $e$ outside
$\{m_y\}$ whose invariant distribution has nonzero pullback by $C$, the
pullback lies in a target distribution space $U_q$ with $q$ matching the
semisimple part of $e$.

This condition is equivalent to the existence of a unique family
$d(e,q)\in U_q$ with the following properties.

* Each row has finite support in $q$ and evaluates after summation to
  the source invariant distribution at $C f$ for every test $f$.
* The induction $J$ formed by `I.withAdjoint` from this family and the
  graph of $C$ has semisimple support. For each $y$ it has a
  `RadicalMeasure` equal in measure to the induced parabolic measure
  of $D,Q,y$.
* The coordinate $J.\mathrm{res}\Gamma(e,m_y)$ vanishes at every target
  basis index $e$ outside $\{n_b\}$.
* The matrix $J.\mathrm{seriesMatrix}\ P\ Q$, which includes the source
  and target measure ratios, has nonnegative real entries and a nonzero
  entry in every row. It is the unique complex matrix $z$ satisfying
  $$
    O_y^M(C f)=\sum_b z_{yb} O_b^G(f)
  $$
  for all $y,f$.

The construction retains the Levi, embedding, places, centre, character
and properness data of $I$. Equality with its original distribution rows
and realization of the condition on the remaining indices are separate
questions.
