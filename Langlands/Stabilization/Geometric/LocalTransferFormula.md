# Compact correction for a supplementary stable form

This module applies the interpolation in `LocalTransferInterpolation` to
the elliptic case of Arthur, *A stable trace formula III. Proof of the
main theorems*, §3, (3.2′), (3.7) and (3.9). The global datum is
nonprincipal. Its localization is identified with the Levi datum of
an individual elliptic summand. The distribution $U$ is the
supplementary term in the individual equations of *A stable trace
formula I. General expansions*, §6.

## Interpolating the corrected values

Let $H$ denote the auxiliary height data and $\pi$ the projection from
the fixed central character setting. At height $b$, the compact input
$q_b f$ is `π.input T b f`, the corresponding ambient slice of a test
in `G.zeroTests T`. For a stable geometric distribution $\delta$ write
$U_q(\delta,f)$ for `H.byStableHeight (π.input T) U δ f`. On a fibre
over $t$ this uses $U(\delta)$ on $q_{H(t)} f$.
`AuxiliaryProjection.correctedForm` is the linear family
$$
  f\longmapsto\bigl(\delta\longmapsto U_q(\delta,f)
                      +\langle\delta,\theta_M(f)\rangle\bigr).
$$
Suppose the unmodified regular row of the supplied compact modification
agrees with $U$ on these inputs. For admissible tests the identity for
the lower correction then gives the modified regular row $\widehat S$
by evaluation of this form (`correctedForm_regular`).

`compact_of_representatives` assumes local compact representatives
of $U_q(-,f)$ on a separating regular set $\Omega$. At each parameter
it adds a representative of the pairing with $\theta_M(f)$, using the
height slice of this orbital function. The `CompactRow` hypotheses on
the **modified** row include a compact-input distribution realizing it,
central covariance, stability of $\Omega$ under shifts and support
modulo the lifted centre for compact inputs. `translates` and `bounded`
give the character law and a compact bound on a height section. This
uses surjectivity of the lift to the source centre, centrality on the
auxiliary group and compact central height fibres. With the finite comparison
`H.HeightComparison D`, total disconnectedness and the locally constant character,
`interpolate_forms` produces a linear map $c$ into compact orbital
classes modulo the full centre. Its pairing gives the corrected form
on **all** stable geometric distributions.

## The supplementary map

`SupplementaryDatum.elliptic_formula_of_local` uses the lower dual
placements and nonprincipality to deduce admissibility. It assumes
$\theta_M(f)$ belongs to the fixed-character almost compact space.
Subtracting it from $c(f)$ gives $\epsilon(f)$ in that space and
cancels the correction for every geometric argument. The matched
individual equations identify $U$ with `individualDifference` on
stable arguments (`LocalizedLevi.supplementary_eq`). Consequently
`cuspidal_of_individual_rows` applies to the regular values with the
input at each point's height. This uses the supplied descent data and
local induction hypotheses, and gives cuspidality for the specified
family of proper Levi restrictions. The resulting `Corrected` datum
contains $\epsilon$, $c$, the full evaluation formula,
$c=\epsilon+\theta_M$, and the regular formula for $c$.

`elliptic_formula_of_individual` specializes to the common regular set
of a target Levi, which separates compact classes by `separates_common`.
It takes finite-dimensional local test quotients and `IndividualGermAt`
data at all auxiliary parameters, including the expansions and the top
term condition on the compact parabolic kernel. `germsOn_of_individual`
uses induction to obtain compact germs for `individualDifference`.
Applying `HasLocalRepresentatives.of_germsOn` with the individual
equations gives the required local representatives of $U_q$.

Alternatively `representatives_of_comparison` in `LocalTransferSlices`
followed by `HasHeightRepresentatives.localize` supplies the local
hypothesis when a separate realization of the comparison defect is
available. The full quasi-split difference in (3.1) vanishes on the
transferred arguments, so that formula alone cannot supply this
realization.
