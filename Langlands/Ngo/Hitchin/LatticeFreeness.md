# The relation of the Springer lattice quotient

Ngô's proof of Proposition 4.15.1 in *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), pp. 85–86, uses a free
lattice in the local Picard group, the corresponding local Springer
quotient and the remaining group action. Here is a derived scheme
calculation for the simultaneous represented quotients `LatticeReduction`.
It identifies the relation of the space quotient directly over an
algebraically closed field.

Write $i:\Lambda\to G$ for the discrete subgroup and $q:G\to Q$,
$r:X\to Y$ for the two fppf quotient maps. The following constructions
use their given representations.

* Over any field `closed_lattice` identifies $i$ as a closed immersion.
  The kernel criterion `quotientKernel` from `Counting.LatticeTransitionProof`
  applies to all test schemes. Apply it to $i$ and to the inclusion of the
  scheme kernel of $q$. This gives mutually inverse maps by cancellation
  against the two monomorphisms. The kernel is closed by separatedness of
  $Q$ over the field. Also `projection_geometry` gives étaleness and
  surjectivity of $q$, by cancellation for the translation action and
  `LatticeOrbit.quotient_geometry`.
* Suppose $K$ is algebraically closed. The subgroup is étale and
  $\Lambda(K)$ injects into its underlying space by evaluation at the
  unique point of $\operatorname{Spec} K$. Precomposition from the spectrum
  of an algebraic closure thus embeds the rational points in the geometric
  points. This proves `point_torsionFree` from the torsion-free hypothesis
  in `Counting.DiscreteSubgroup`.
* For `free_point`, take $z\in X(K)$ whose stabilizer in $G$ is
  quasi-compact. The image of this stabilizer is contained in a
  quasi-compact open of $G$. Its inverse image under $i$ is quasi-compact
  by closedness of the immersion, hence finite in the discrete space
  $\Lambda$. If $d\in\Lambda(K)$ fixes $z$, each nonnegative power also
  fixes it. The proof constructs the point of the stabilizer fibre for
  each such power. Their images lie in that finite preimage, so the powers
  form a finite set. Thus $d$ has finite order and equals the identity.
  This argument needs no finite-field model.

Assume now that $X$ is locally of finite type and the stabilizer bound
holds at every $K$-point. Following the open unit argument of
`Counting.LatticeOrbitProof`, `free` considers the stabilizer of the
restricted action. Its group projection takes every closed point to
the unit by `free_point`. The stabilizer is locally of finite type, so
every point specializes to a closed point. The unit of the étale group
is open, hence the entire projection factors through it, including on
nonreduced tests. Applying this to the difference of two translators
proves injectivity on every test.

`kernel_torsor` applies `LatticeOrbit.quotient_geometry` to $r$ and
identifies the lattice translators with the kernel of $q$. It gives an
étale surjection and a unique kernel translator between any two lifts
on a given test. Finally `relationIso` uses the pullback criterion
`SchemeAction.isPullback_of_point_of_exact_orbits` for the identity
family on $X$. It identifies $\Lambda\times X$ with $X\times_Y X$.
`relationIso_fst` and `relationIso_snd` identify the two maps to $X$ as
$(d,x)\mapsto i(d)x$ and $(d,x)\mapsto x$. The hypotheses leave the
existence of the quotient schemes and the geometric stabilizer bound
for the particular local models separate.
