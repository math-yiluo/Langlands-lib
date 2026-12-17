# Localizing orbital transfer on the regular compact chart

This internal reduction gives sufficient analytic hypotheses for [joint recovery on available tests](CompactExtremalNormalization.md). It uses [SimultaneousTransfer](../SimultaneousTransfer.md) with fixed Haar coordinates. Let $A$ be the twisted tests, $B$ the endoscopic tests with stable orbital forms, $N$ the twisted distribution, $S$ the stable character on $B.Q$ and $T:A.Q\to B.Q$ a linear transfer. The resulting pair is `LocalFormPair.ofTransfer N S (T.comp A.classOf)`. The orbital condition `rows.IsTransfer T` enters separately from all distributional identities.

## One sheet and the two Weyl formulas

At each regular unitary tuple $z$ use a small angular patch in the source torus, avoiding all collisions of squared coordinates. In the unitary application take the source class of $\delta=kJ^{-1}$ with ordered eigenvalues $x$ of $k$, and the matching stable classes indexed by the shuffles $i$ into two blocks. The norm tuple is $((-1)^{n-1}x_j^2)_j$. The patch should separate permutations and the other rational preimages of this norm. Integrate in one local ordering, with no further Weyl-group division. `Patch` stores a measure $\mu$ in these coordinates, a full twisted determinant $D$, the orbital indices and source tests $f_j$. Outside the patch the indices can be extended arbitrarily, since all integral identities use its measure. Identifying the indices and verifying the formulas for actual orbital integrals are application hypotheses.

Write $O_x$ for the source orbital integral and $m_j(x)=D(x) O_x(f_j)$. `Shrinks` requires $\mu$-almost every point to be regular, $m_j$ integrable of mass and total variation one, and the nonzero set of $m_j$ eventually contained, up to null sets, in every ball about $z$. Producing such tests in the **available** space is essential. For example, localization by unrestricted bumps would require a separate approximation argument if only finite compact types are available.

* `TwistedWeyl` is $N(f_j)=\int m_j(x)\chi(x)\,d\mu(x)$ for the unnormalized regular twisted character.
* `StableWeyl` applies to every $y\in B.Q$ matching $f_j$ on the regular rows. Let $P_i$ be the stable character at the matching point, $SO_i$ its stable orbital coordinate, $J_i$ the absolute norm derivative and $R_i=D/D_{H,i}$ the full Weyl determinant ratio. The required identity is

  $$ S(y)=\int\sum_i\frac{D(x)J_i(x)}{R_i(x)}\, SO_i(y) P_i(x)\,d\mu(x). $$

  This includes the change to source coordinates and absence of contributions elsewhere. Use compatible centralizer and quotient measures, with the same angular measure as in the twisted formula. In the compact square map the local derivative is $2^n$. The full twisted determinant includes the radial factor. No averaging over the degree of the square map is built into this local formula.
* `Isolates` states that on these tests the matching row at $i$ reduces to $\Delta_i(x) O_x(f_j)$ for almost every $x$, where $\Delta_i$ is the orbital coefficient for the selected rational source class. This needs the transfer factors on that class and vanishing of the other terms in the row.

## Limit argument

`LocalizedTransfer` combines these requirements with integrability of the two weighted densities. Both densities must be continuous within the regular torus, as separate hypotheses of `chartLimits_of_transfer`. The proof inserts $y=T([f_j])$ into the stable formula and uses the row equality and isolation to obtain the integral of $m_j$ times

$$ \operatorname{pullback}(x)=\sum_i \frac{\Delta_i(x) J_i(x)}{R_i(x)} P_i(x). $$

`Patch.limit` subtracts the constant value at $z$ inside each integral using mass one. Continuity gives variation at most $\varepsilon/2$ on a sufficiently small ball. Eventual concentration and the integral of $|m_j|$ give the same bound on the error. Applying this to both densities gives `ChartLimits` on the same sequence. This argument does not assert a trace identity or a normalization of a spectral multiplier. It uses no equality on the singular locus.
