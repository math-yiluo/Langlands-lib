# Comparison of the proper Levi integrals

Arthur, *A stable trace formula I*, §10, pp. 143–144, reduces Theorem
10.6 to comparing (10.19) and (10.20). This module proves a conditional
version of that reduction and the ensuing two identities. It uses the
counting argument on pp. 134–136 and the spectral inversion after
(10.20).

Fix a vertex, a nonnegative radius and a level test. Let \(B\) be the
difference of the invariant and unitary series. Write \(E\) for the sum
over the inner Levi labels \(j\) of \(q_j\) times `OrbitRows.term`,
the integral of the column coefficient against the representation value.
Write \(S\) for the sum with the same weights of `rows.evaluate` on the
stable values \(V_j\). These expressions model the right sides of
(10.16) and (10.17).

* `Series.LowerExpansion` supplies the lower stable expansions on
  matching tests at the shifted radii. Its hypotheses include vanishing
  of the lower residual on the unstable subspace, integrability of the
  extension terms and a description of the marked pairs.
* `Comparison` gives Levi inclusions on the quasisplit form, transport
  of rows and measures with Weyl counting data, and the orbit estimates
  of `OrbitRows`. At a quasisplit vertex it identifies the stable
  correction on each row with the corresponding \(V_j\).
* `Comparison.proper` applies `Series.proper_integral` to collect the
  extension integrals. The Levi correspondence identity removes the
  nonmatching terms under a vanishing hypothesis. Row inversion gives
  \(E\) and stable alignment gives the correction. Thus the proper sum
  is \(E-\epsilon(G)S\). This step works for any series with the given
  lower expansions.
* `Comparison.weighted` uses `Missing` and `StarLevis.vanishing` to
  obtain that vanishing hypothesis from matched marked forms and the
  global vanishing statement. For quasisplit \(G\), `Identification`
  matches the representation terms individually with the ordinary
  tuple, so the ordinary difference equals \(E\). `weighted_iff` then
  gives the endoscopic difference \(E\) in general and the stable
  difference \(S\) in the quasisplit case.

`Comparison.absolute` gives integrability of each representation
integrand and, for quasisplit \(G\), each stable integrand. It uses the
orbit estimates and transports integrability of the invariant rows
back to the quasisplit form before subtracting the extension sum.
The estimates, counting statements, identifications and lower
expansions are inputs. The module does not construct the spectral
objects of §§6–7 or deduce these inputs from (3.13).
