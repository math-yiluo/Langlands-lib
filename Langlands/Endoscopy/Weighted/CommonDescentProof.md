# Both descent sums in the same centre coordinates: proof

`Langlands.Endoscopy.Weighted.commonDescent` proves
[`CommonDescentStatement`](CommonDescent.md), the expansions (16) of
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3,
pp. 161–164, written with the coefficients `cI` and `cJ` of
[`FixedCenterDiagram`](FixedCenterIndices.md). It combines two results of the
Library: `ellipticParameters`, the proof of
[`EllipticParametersStatement`](EllipticParameters.md) in
[`EllipticParametersProof`](EllipticParametersProof.md), and
`descentReindex`, the proof of [`DescentReindexStatement`](DescentReindex.md)
in [`DescentReindexProof`](DescentReindexProof.md). The module itself
performs no index calculation; every coefficient is matched by rewriting
along the fields of `RealizesCenters`.

## Rewriting one contributing parameter

Fix \(x=(q,\bar L)\) in `D.Common` and a `FixedCenterDiagram` \(P\) with
`D.RealizesCenters Z x P`. Four lemmas in the namespace
`EllipticDiagram.RealizesCenters` translate the data of \(P\).

* `fiberIndex_eq`. The fields `fixedAmbient`, `barredFixed`, `projection`
  and `fixedLevi` turn `P.fiberIndex` into `(D.proj L).fiberIndex`, since both
  are the index of the source stabilizer in the pull-back of the target
  stabilizer intersected with the source translations.
* `barredIndex_ne_zero`. By `barredAmbient` and `barredInduced`,
  `P.barL.relIndex P.barLs` is the centre index of the projected lift in the
  barred ambient centre. This is the second condition, (10), in the definition
  of `Common`, so it is nonzero.
* `cI_eq`. With `barredLevi`, `barredEndoscopic`, `barredAmbient` and
  `barredInduced`, the quotient \([\bar H:\bar R]/[\bar L_s:\bar L]\) in `cI` is
  the real cast of the rational `EndoscopicLifts.coefficient` of the projected
  lift `(D.eI x).2`. Hence
  \(P.cI(d)=d\,i_{B_L}(e_I(x))/f_L\) with \(f_L\) the fibre index at \(\bar L\).
* `cJ_eq`. With `ambient`, `levi`, `endoscopicLevi`, `induced` and
  `epsilonLevi`, the first factor of `cJ` is the coefficient of the source
  lift `(D.eJ x).1`. The second factor is `stableDescentCoeff d` for the
  induced centre at \(q\), the endoscopic Levi centre and the centre
  \(Z(q,L_\epsilon)\) of the epsilon Levi `D.forward q L`.

## The statement

`ellipticParameters` applied to `D` with `Compatible` and `CenterProduct`
gives bijectivity of `D.eJ`, surjectivity of `D.eI`, the cardinal of every
fibre of `D.eI` at \((\bar L,p)\) as `(D.proj L).fiberIndex`, nonvanishing of
these indices when `D.J` is finite, and the equality
`D.dI x.2 = D.dJ x.1 (D.forward x.1 x.2)` on `Common`. Here `D.J` is finite as
the image of the finite type `D.Common` under the surjection `D.eJ`.

*Nonvanishing.* For each \(x\) the barred ambient index is
`barredIndex_ne_zero`. The fibre index of \(P_x\) equals that of the
projection at \(\bar L\) by `fiberIndex_eq`, and it is nonzero at the point
`D.eI x` of `D.I`. The determinants agree by the last conclusion of
`ellipticParameters`.

*Expansions.* The lemma `commonDescent_of_reindex` derives the statement from
`DescentReindexStatement` at the common set \(C=\) `D.Common`, the maps
`D.eI`, `D.eJ` and fibre sizes \(n(\bar L)=\) `(D.proj L).fiberIndex`. Its
hypotheses are the three conclusions of `ellipticParameters` listed first.
Each of its two sums over `Common` is compared term by term with the sum of
the statement. In the barred sum the coefficient
\(d_I(\bar L)\,i_{B_L}(p)/n(\bar L)\) is `cI` by `cI_eq`. In the epsilon sum
the coefficient \(i_D(q)\,e(q,L_\epsilon)\) is `cJ` by `cJ_eq`, after
replacing \(d_J(q,L_\epsilon)\) with \(d_I(\bar L)\). The theorem
`commonDescent` applies this lemma to `descentReindex`. The universes of
`DescentReindexStatement` are instantiated so that its parameter type is
`D.Common`, which lies in the maximum of the universes of the source torus
and of the barred Levi index.
