# Central translation and the transpose of transfer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.8, p. 309, compare the stable side at $\xi(x)\delta$ with the ordinary
side at $x\operatorname{transfert}(\delta)$. `ShiftTransportStatement` gives
sufficient hypotheses for both the translation identity and the reduction of
translated support to equisingular classes. It takes `DenseDetectionStatement`
and `ShiftCentralizerStatement` as inputs. The latter is used for individual
semisimple classes. The conclusion concerns their finite sums.

Use the orbital families `A` for the twisted Levi and `B` for the endoscopic
Levi in the fixed Haar frames of [SimultaneousTransfer](../SimultaneousTransfer.md).
Then $T:A.Q\to B.Q$ satisfies the transfer identity on regular rows and
$T^*$ acts from the stable dual to the twisted dual. Here the ambient group
for the **rows** is the twisted Levi. The larger group in which one needs
equisingularity only enters the centralizer condition.

## Detecting local support

Use $C$ for the stable semisimple classes, $Y$ for the geometric invariants on
the twisted side and $d:C\to Y$ for the comparison. With regular index maps
$p:A.\mathrm{Index}\to Y$ and $q:B.\mathrm{Index}\to C$, take the two local
filters at $c$ to be

$$
 p^{-1}\mathcal N(d(c)),\qquad q^{-1}\mathcal N(c).
$$

`classFilter` denotes this inverse image of a neighborhood filter. The local
quotient and dual conventions are those of [OrbitalGerm](OrbitalGerm.md),
following I.5.1, pp. 119–120 and I.5.4, pp. 129–130. Realizing these filters
as the invariant neighborhoods for a particular pair of groups is a separate
geometric input.

`MatchedInvariants` says $p(i)=d(q(j))$ for every nonzero coefficient of row
$j$. Continuity of $d$ then implies `RowsNear` by taking inverse images of
neighborhoods. The proof works even when the class over $d(c)$ has no rational
representatives. If $q$ is continuous, inverse images of open neighborhoods
provide an open basis. `detects_of_invariants` then uses dense detection with
the density of the matching locus and continuity of stable evaluations.

## Translation on tests and distributions

An `OrbitalTranslation` supplies the pullback on raw tests, a permutation $a$
of the regular indices and a nonzero scalar $u_i$ for each index. Its law is
$O_i(f^a)=u_i O_{a i}(f)$. For central multiplication one uses $f^a(\gamma)=
f(a\gamma)$. The scalar allows for a change of rational representative. The
law preserves the joint kernel. The induced `onTests` preserves the Haar
coordinate of a pure tensor, and `onDist` is its transpose. Given a continuous
shift $\sigma$ of the classes with $q(bj)=\sigma(q(j))$, `onDist_local`
proves that the local dual at $c$ maps to the local dual at $\sigma(c)$.
Indeed, test vanishing at the latter pulls back to vanishing at the former.

For a stable translation $b$ with scalars $v_j$, `TranslatedRows` requires
preservation of the matching locus and the following relation on coefficients
$k$ of the finite rows, including their zero entries.

$$
 v_j k_{b j,a i}=\chi\, k_{j,i}u_i.
$$

When $\chi=1$, `TranslatedRows.dualMap` proves the translation identity on
**every** distribution. Both sides of the test identity are continuous on the
stable index set. On its dense matching locus, evaluate on a raw test, use
transfer and change the finite summation variable by $a$. The scalar identity
identifies both the summation supports and the summands. Separation on the
orbital quotient gives equality of the test classes. Transposing gives the
claimed equality on distributions.

## A sufficient row calculation for unramified data

`UnramifiedCoefficient` uses a pair of twisted spaces and the formula of
I.6.3, pp. 159–160, with the row normalization of I.2.4, pp. 34–35. For a
fixed choice of diagram data $e$ it has the form

$$
 k(\delta,\gamma)=s\,W_e(\operatorname{ad}\gamma)
 \frac{\widetilde\lambda_z(\gamma)}{\widetilde\lambda_{\zeta_1}(\delta)}
 [Z_M(\gamma;F):M_\gamma(F)]^{-1}.
$$

Here $s$ is the nonzero common scale, in particular $d(\theta^*)^{1/2}$ for
locally corresponding centralizer measures. `neutral` supplies the subgroup
of rational points of the connected centralizer as a function of the twist.
The full rational centralizer is `TwistedSpace.centralizer`. The inclusion
and finite index are hypotheses on matching pairs. Off the diagrams the
coefficient is zero. `value_ne_zero_iff` proves that the support is exactly
the pairs admitting diagrams, so comparison of invariants for the diagrams
implies `MatchedInvariants`.

The fixed diagram data retain the torus and auxiliary choices common to a
pair and its central translate. The factor $W_e$ represents the product of
$\Delta_{II}$ and the inverse pairing of I.6.3. With these choices fixed, the
root expressions in I.2.2, p. 33, use norm roots on the torus coordinate
$\nu$, which are insensitive to the center. The pairing uses $\nu_{\rm ad}$.
The presentation by an adjoint parameter is an input. It includes neither a
construction of the diagrams nor a construction of the cohomological pairing.
The source conjugacy law for the normalized coefficient uses the convention
of I.2.1, p. 28, with character $\omega(g)$ for $g^{-1}\gamma g$.

`UnramifiedLift` records each extended character, its left transformation law
and triviality on a subgroup containing a neighborhood of one, as for the
hyperspecial subgroups in I.6.3. `UnramifiedCoefficient.central` proves
invariance under matching central shifts in these subgroups when the diagram
data can be kept fixed. Central multiplication leaves the twist and hence the
full centralizer, the given neutral subgroup and $W_e$ unchanged. Both character
multipliers are one. The same argument off the matching locus uses preservation
of the absence of diagrams.

`UnramifiedCoefficient.translatedRows` applies this computation to continuous
homomorphisms from a common group of shifts. It uses full stable points with
unit scalar, and source indices permuted up to conjugation by $g$ with scalar
$\omega(g)$. In the latter convention the new representative is
$g^{-1}(x\gamma)g$. The two open subgroup conditions hold simultaneously near
one, independently of the row, giving `TranslatedRows` with multiplier one.
The raw orbital transformation laws and the comparison of diagrams remain
hypotheses.

## The two conclusions for shifts

`GeometricShifts` uses $\xi=\texttt{torusMap}\ D$. It requests
$T^*(\xi(x)\delta)=xT^*\delta$ near one uniformly in $\delta$. For each
$\delta$ in the stable geometric submodule it also requests membership of
$\xi(x)\delta$ in the sum of the local duals at equisingular classes, for
sufficiently small translates with $\alpha(x)\ne1$ for every $\alpha\in S$.
`GeometricShifts.eventually` puts the two conclusions on a common neighborhood
for the given distribution.

`ShiftTransportStatement` asks for the two local filter properties and
`GeometricShifts` with the connected fixed-group predicate of
[ShiftCentralizer](ShiftCentralizer.md). The statement allows a locally
constant character as common row multiplier, which is one near the identity.
No uniform neighborhood over all semisimple supports is required for
equisingularity.
