# Singular elliptic tests and the simultaneous image theorem

`LocalFamily.Grading.nonarchimedean_iff_indicators` relates the exact
`NonarchimedeanStatement` for the local diagram to a condition on the
elliptic systems. For each elliptic datum, at each point of its singular
source set, one requires a neighborhood in which each sufficiently local
compact open indicator containing the point agrees on the singular source
set with a test having a stable match. This is `LocalIndicators`. No
further condition on indicators for proper
pairs occurs here. The criterion concerns the image in the simultaneous
diagram. Full matching equations on every exceptional proper row are a
separate conclusion treated in `IndicatorFamilies`.

The equivalence assumes row laws and compatibility, source separation,
generic proper detection, elliptic inversion, finitely many source
representatives, source germs over a zero dimensional parameter space,
target leading cuspidality, generic lifting on the proper cuspidal
spaces, local comparison and elliptic slice variation. These are
substantive inputs. There is no hypothesis of transfer existence on all
proper Levi tests.

## Proof

Any transfer gives orbital solutions at the elliptic coordinates, so its
existence puts the entire source in the transfer domain. Conversely,
`existsMatches_iff_indicators` uses slice variation to turn the indicator
condition into elliptic existence. `toDomain` then regards any orbital
class as a member of the domain. Uniqueness on the stable quotients
identifies the elliptic projection of `domainTransfer` with the ordinary
product transfer there. The three image conclusions follow separately.

* `transfer_injective` uses the kernel detection of `DomainFiltration`.
* `sourceLifting_of_germs` applies the finite gluing of source lifts in
  `LocalGrading` and places the lifts in the domain. `transfer_range`
  uses the resulting surjectivity of `domainTransfer` onto simultaneous
  tuples, then projects to the elliptic coordinates.
* `transfer_cuspidal_of_local` transports `domainCusp_image` to the full
  source. This step requires neither graded lifting nor detection.

Finally `transfers` and `unique` give the matching equations and uniqueness
of the linear map. This reduction combines the degree argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.2, p. 76 and I.4.11(i)–I.4.12, pp. 95–97, with the local
indicator criterion for the singular part of individual transfer.
