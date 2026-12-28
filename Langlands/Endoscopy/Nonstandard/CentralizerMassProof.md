# Equal positive masses from the stabilizer comparison

This module proves `MatchedMassReductionStatement` of
[UnitRealizationMasses](UnitRealizationMasses.md), as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.matchedMassReduction`:
`CentralizerIsogenyStatement` implies `MatchedMassStatement`. In words: if the
rational stabilizers of matched regular points are related by continuous
homomorphisms whose two composites are the same power prime to $p$, and if near
zero the first homomorphism carries Lie exponentials to Lie exponentials of a
multiple, prime to $p$, of the centralizer identification, then matched measure
families give the positive parts of the stabilizers equal masses.

The auxiliary results are in the namespace
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.CentralizerMass`.

## Groups

- `tendsto_pow_map`: a continuous homomorphism $f$ preserves the convergence
  $x^{q^n} \to 1$.
- `bijOn_of_power`: let $P \le G$ and $Q \le H$ be pro-$p$ subgroups of
  Hausdorff topological groups, and $f : G \to H$, $g : H \to G$ homomorphisms
  with $g(f(x)) = x^m$ and $f(g(y)) = y^m$, where $p$ is prime to $m$. If
  $f(P) \subseteq Q$ and $g(Q) \subseteq P$, then $f$ is a bijection from $P$
  onto $Q$. By `Langlands.Ngo.Nonstandard.proPPower` the power $x \mapsto x^m$
  is a bijection of $P$ and of $Q$; injectivity of the power on $P$ gives
  injectivity of $f$ on $P$, and surjectivity of the power on $Q$ gives
  surjectivity of $f$ onto $Q$.

## Exponential charts

For a chart `c : Weighted.RationalLie.SubgroupExp L G` (an open additive
subgroup `c.src` of `L` and a map `c.f` that is additive on it):

- `chart_nsmul`: `c.f (k • V) = c.f V ^ k` for `V` in the source;
  `chart_neg`: `c.f (-V) = (c.f V)⁻¹`.
- `chartImage c W`: the image of an additive subgroup `W ≤ c.src`, a subgroup
  of `G`.
- `chartPreimage c U`: the points of the source sent into a subgroup `U`, an
  additive subgroup of `L`.

## Topology of stabilizers and centralizers

- `cartan_top`: the centralizer `LieKernel.Cartan G x` of a rational Lie
  element is a locally compact, second countable Hausdorff additive group. It
  is closed in the finite-dimensional Lie algebra with its module topology
  (`LieKernel.CartanExponentialProof.lie_top` and `cartan_closed`).
- `cartanEquiv_continuous`: an $F$-linear isomorphism between such
  centralizers is continuous, since it extends to a linear map of the ambient
  Lie algebras, which is continuous for the module topologies.
- `centralizer_top` and `centralizerEquiv_continuous` are the same facts for
  `centralizerLie A Y` of [TripleTransfer](TripleTransfer.md), which is
  definitionally the centralizer `LieKernel.Cartan A.group Y`; the module and
  the measurable structures on the Lie algebra are both the module topology
  and its Borel structure.
- `stabilizer_top`: the stabilizer of a rational Lie element in $G(F)$ is a
  locally compact, second countable Hausdorff group, being closed in $G(F)$
  (`Weighted.RationalLie.stabilizerStatement`).
- `positive_subgroup`: for a regular toral point `X` and a rational point `Y` of
  `stableToralClass A.pin X`, `positiveStabilizer A Y` is the carrier of an
  open pro-$p$ subgroup of the stabilizer, with $p$ the residue
  characteristic. By `Weighted.regularToralStabilizer` and
  `Weighted.RationalLie.stabilizerStatement` the stabilizer is isomorphic, as a
  topological group, to the rational points of a torus $T$; the positive part
  is the preimage of `torusPositive T` ([TorusPositive](../Weighted/TorusPositive.md)),
  which is open and pro-$p$ by `Weighted.torusPositive_properties`.

## Equal masses

`mass_eq` is the comparison for one pair of points. Let `Y` and `Z` be rational
points of the stable classes of regular toral points `X` and `X'`, with orbit
measures `mA` and `mB`, a linear isomorphism `e` of the centralizers carrying
`mA.dV` to `mB.dV`, and homomorphisms $f$, $g$ of the stabilizers as in
`CentralizerIsogenyStatement`, with powers $m$ and $k$ prime to $p$ and an open
neighbourhood $O$ of $0$ on which $f$ carries the Lie exponential of $V$ to the
Lie exponential of $k \cdot e(V)$. Then `mB.dt` and `mA.dt` give the positive
parts of the two stabilizers the same mass. The proof:

1. Both points are regular (`LieKernel.toralReps`), so each stabilizer has an
   exponential chart `cA`, `cB` on its centralizer
   (`Weighted.RationalLie.TorusChart.stabilizer_chart`, a private lemma of
   [CoverTorusMeasuresProof](../Weighted/CoverTorusMeasuresProof.md)), whose
   values are Lie exponentials. Since Lie exponentials are unique
   (`LieKernel.CartanExponentialProof.lieExponential_unique`), the set of
   exponentials of a subset $W$ of the chart source is `cA.f '' W`.
2. By `positive_subgroup` the positive parts are open pro-$p$ subgroups $P_A$
   and $P_B$. A continuous homomorphism preserves the positive test, so
   $f(P_A) \subseteq P_B$ and $g(P_B) \subseteq P_A$, and `bijOn_of_power`
   makes $f$ a bijection from $P_A$ onto $P_B$.
3. Intersect the chart sources, the preimages of $P_A$ and $P_B$, the
   neighbourhoods of the exponential relations of `mA` and `mB` (the field
   `exponential` of `OrbitMeasures`), $O$, and the preimage under `e` of the
   corresponding set on the other side. This gives an open neighbourhood
   $O_A$ of $0$ whose image under the chart is open in $P_A$. The group $P_A$
   is profinite, so (`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`)
   it has an open subgroup $U \subseteq$ `cA.f '' O_A`.
4. Its logarithm $L$ = `chartPreimage cA U` is an open additive subgroup
   inside $O_A$ with `cA.f '' L = U`, so `mA.dt U = mA.dV L`. Its image
   $L_B = e(L)$ is an open additive subgroup inside the source of `cB`, and
   $U_B$ = `chartImage cB L_B` is an open subgroup of $P_B$, hence pro-$p$.
5. For $V \in L$, $f(\mathrm{cA.f}\ V)$ is the exponential of $k \cdot e(V)$,
   which is `cB.f (e V) ^ k` by `chart_nsmul`. So $f(U)$ is the image of $U_B$
   under the $k$-th power, which is $U_B$ by `Langlands.Ngo.Nonstandard.proPPower`.
   Hence $f$ is an isomorphism of the compact open subgroup $U$ onto an open
   subgroup (`Langlands.Ngo.Nonstandard.IsCompactOpenIso`), and
   `mB.dt (f '' U) = mB.dV L_B = mA.dV L = mA.dt U`, the middle equality
   because `e` carries `mA.dV` to `mB.dV`.
6. So the Haar measures `mA.dt` and `mB.dt` match through $f$ on $U$
   (`Langlands.Ngo.Nonstandard.MatchesHaar`). Since $f$ is also a compact open
   isomorphism on $P_A$, `MatchesHaar.image_eq`
   ([HaarTransportProof](../../Ngo/Nonstandard/HaarTransportProof.md)) gives
   `mA.dt P_A = mB.dt (f '' P_A) = mB.dt P_B`.

## The reduction

Given the bound $N$ of `CentralizerIsogenyStatement` for a rank bound, take the
same bound for `MatchedMassStatement`. For matched measure families `D` and `E`
and indices `i` and `k`, the matching `T.toLeviTriple.MatchedMeasures D E`
gives a centralizer isomorphism `e` that identifies the centralizers and
carries the Lie measure of `D.measures i` to that of `E.measures k`. The
isogeny statement, applied to `D.point i` and `E.point k` (in the stable
classes of `X` and `T.toLeviTriple.lieMap X` by `D.reps.mem` and `E.reps.mem`),
gives the homomorphisms, and `mass_eq` gives the equality of the positive
masses; the regularity of `T.toLeviTriple.lieMap X` comes from
`LeviTriple.toralRegular_lieMap_iff`.
