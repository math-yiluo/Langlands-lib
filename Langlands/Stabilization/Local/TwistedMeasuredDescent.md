# Descent of the measured compact endoscopic sum

Mœglin–Waldspurger VIII.3.9 (vol. 2, pp. 968–969) sums the individual
compact integrals using the distribution transfers of II.1.15 (vol. 1,
pp. 257–258).
The proof of VIII.4.1(i) (vol. 2, pp. 970–972) treats a single transfer
first. Here that computation gives a criterion for independence of the
chosen decomposition. The compact estimate uses VIII.4.2 (pp. 972–973).

## Measures and transfer

Use fixed Haar coordinates as in vol. 1, II.1.1–2, pp. 184–186.
The test \(f\) in `X.tests.Q` represents an invariant orbital class
with its factor in \(\operatorname{Mes}(G(F))\). The geometric input
\(\gamma\) carries the dual line \(\operatorname{Mes}(M(F))^*\).
Each stable input \(d_i\) uses the corresponding dual Levi measure
line in the auxiliary transfer coordinates. In the decomposition
of II.1.15, pp. 257–258, the map `E.transfer` is the sum of ordinary
distribution transfers, dual to the test transfers \(T_i\) of `E.levi`.
Thus for a Levi test \(u\),
\[
  \gamma(u)=\sum_i d_i(T_i u),\qquad
  {}^c I^{\tilde G,\mathcal E}_{\tilde M}(\gamma,f)
    = \sum_i {}^c I^{\tilde G,\mathcal E}_{\tilde M}(\mathbf M'_i,d_i,f).
\]
The second sum uses VIII.3.9, pp. 968–969. The center index ratios
of II.1.12, pp. 229–230, occur inside the individual terms. There is
no additional weight on the ordinary distribution transfers.
The regular mass `M.tests.eval p.val` is the Levi orbital integral
multiplied by \(|D^{\tilde M}(p)|_F^{1/2}\), with the Levi character
on the conjugating element and quotient measure from the chosen
Levi and neutral centralizer Haar measures.

## Hypotheses and conclusion

Fix the Levi transfer data `E` and a measured family at every ambient
parameter of every Levi datum. `MeasuredLevi.Evaluates` requires the
row formula on all ordinary lifts from `TwistedMeasuredRows`. This
retains its measured perturbation, stable comparison and induction
hypotheses. For common parameters `P` on the source and `Q` on the
auxiliary spaces we require agreement on the matching locus as in
`TwistedParameters`. A tuple is carried over `D` if each stable geometric
input admits a **finite** set of carrying labels contained in `D` on
its own auxiliary space. More precisely, `CarriesOne` requires a finite
\(W\subseteq D\) such that the input annihilates every test vanishing
on the preimage of \(W\). That preimage is closed by continuity and the
Hausdorff property. Testing vanishing on the preimage of all of `D`
could also admit masses at boundary points when `D` is open and dense.

`MeasuredLink` supplies the lower endoscopic forms and compact theta
maps. For a stable input carried over `D`, its single-transfer premise
requires the data of one of the two arguments of VIII.4.1(i).

* In the principal case `LinkExpansion.Principal` uses the ordinary
  compact recursion, comparison above the bottom and equality after
  stable projection at the bottom.
* In the transferred case `LinkExpansion.Transferred` supplies the
  smaller stable links and the transfer assembly of the theta maps.
  The auxiliary operator must agree with the measured individual
  integral on this stable input. Extensions off the stable space need
  no identification.

These are hypotheses on the supplied systems. The proposition does
not construct the lower comparisons or the transfer assembly.
`MeasuredLink.compact` evaluates the sum of the lower forms on the theta
maps, including the top term.

`TwistedMeasuredDescentStatement` asserts uniqueness of the measured
rows and identifies the weighted sum of every carried tuple with
`compact` on its ordinary transfer. Two such decompositions of the same
distribution give the same value. For each test a single compact set
of labels controls vanishing on geometric distributions supported over
finite subsets of `D` and on common regular masses with label in `D`.
For the regular application take labels whose auxiliary fibres are in
the strongly regular locus of VIII.3.9. The support-preserving lift
of a regular mass uses the singleton of its label. On the full space
finite sets of carrying labels exist by geometricity and invariance
of the labels under twisted conjugacy. If the single-transfer hypotheses
hold over the entire parameter space, the kernel inclusion of II.1.15
follows and `LeviTransfers.integral` agrees with `compact` on all
geometric distributions. This last implication requires the additional
formulas at singular inputs. The resulting identification is in the
same Haar coordinates as II.1.15, pp. 257–258.
