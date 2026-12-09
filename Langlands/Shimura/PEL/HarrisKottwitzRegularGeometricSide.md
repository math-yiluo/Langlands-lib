# The regular Harris geometric side in covolume form

`RegularAdelicClassesMetStatement` expresses the rational lifting of
ordinary adelic classes in the stable class of a real-elliptic regular
rational point in the division case. `HasStableLocalComponents` means
conjugacy over \(\mathbb C\) at infinity and over the algebraic closure of
the completion at every finite place. The lift is geometrically conjugate
to the initial rational point over \(\overline{\mathbb Q}\), and its images
are conjugate to the prescribed points in the real and finite adelic
groups themselves. The vanishing of the adelic obstruction for the Harris
group is Kottwitz, *On the \(\ell\)-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §2, Lemma 2,
p. 658.

`RegularCentralizerCovolumeStatement` gives the regular case of
`rationalCentralizerCovolume_eq_of_finiteConj`. The real centralizers use
the same Harris orbital density scale on the multiplier slice, and the
finite centralizer measures are transported by finite adelic conjugation.
The covolumes use the product of those two measures and counting measure
on the rational centralizer subgroup. For a real-elliptic rational entry
the covolume is the total mass of the real slice centralizer times the
finite adelic covolume. In that factorization the finite measure is
pulled back through `similitudeCentralizerPointsContinuousEquiv` to the
torus. Its quotient by the rational diagonal uses
`FiniteCentralizerQuotient`, so the factorization uses the count's
normalization when the finite measure is the one transported from the
ordinary and twisted centralizers of a triple.

The direct covolume comparison fixes the finite conjugacy class.
`RegularStableCentralizerMeasures` implements the comparison across
finite conjugacy classes in §3 of
`notes/harris/kottwitz-lefschetz-side-programme.md` with common real and
finite torus measures throughout a stable class.

`HarrisKottwitzRegularGeometricSideStatement` gives the regular-support
form of `HarrisKottwitzLemma41Statement` in centralizer covolumes. It
uses the finite test \(\phi\) supplied to `GeometricSide`, with
`HasRegularFiniteSupportAt` at the chosen place, together with the real
test supplied there. The outer index consists of rational regular classes
modulo geometric conjugacy. The inner index consists of ordinary
conjugacy classes of pairs of real and finite adelic points in the local
stable class of that rational class. In particular both members of the
pair are taken up to ordinary conjugacy. The regrouping includes rational
lifting for all these classes and uses any such lift for each summand.
The separate `RegularAdelicClassesMetStatement` singles out the
real-elliptic case.

The specialization in §3 takes \(\phi\) to be the prime-to-\(p\) Hecke
test times the ordinary spherical base-change test from the datum at
\((\theta,j)\). The hypothesis `IsProductHaar` specifies the ambient Haar
measure for both sums. It is the product of the chosen \(\mu_1\) on the
real slice and the finite Haar measure assigning mass one to the full
ordinary subgroup \(K_U\) of the level \(U\).

For each stable class `RegularStableCentralizerMeasures` chooses a
rational reference point, a Haar measure on the reference torus's real
slice, and a finite product Haar measure from the factors at \(p\) and
away from \(p\). Its rational quotient measure uses their product and
counting measure on the rational diagonal. `RegularCentralizerTransport`
restricts conjugation by a rational algebra unit to the centralizer
algebras. Commutativity in the regular case makes the Gram twist of the
involution trivial. The induced adelic isomorphism preserves the
rational diagonal and transports the two Haar factors to each lift.
The real Haar can be chosen at the density scale used for the real
orbital factor.

`RegularGeometricOrbitalData` uses the transported product for both
compatible quotients at the lift. The statement equates the rational
quotient mass of every lift to the reference quotient mass. For a
real-elliptic reference, the mass factors as the real slice mass times
the finite covolume from `FiniteCentralizerQuotient`. The constructor
`RegularStableCentralizerMeasures.ofTriple` takes the rational entry of
a count triple as reference and copies its finite Haar and its finite
quotient measure. With this choice the factorization uses the count's
finite covolume and the summand uses the count's relative Hasse-kernel
cardinality. This cardinality counts the rational conjugacy classes
above an ordinary adelic class. The regrouped summand multiplies it by
the covolume and the integral of the product test on the ordinary
orbital quotient. The summand has finite support.

The regrouping is the regular restriction of the rational geometric
expansion in Kottwitz, Invent. Math. 108 (1992), (4.1) and Lemma 4.1,
p. 660, using the vanishing in Lemma 2 and the adelic obstruction
calculation of Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), §§6.5–6.6, pp. 382–383, and (9.6.5), p. 395.
