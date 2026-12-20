# Ordinary unit germs from orbit formulas and compact integrals

`UnitRealizationStatement` combines the ordinary deformation of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2 (3), pp. 187–189 and II.1.5, pp. 194–196, the two-center
argument of II.1.7, pp. 199–203, and the unit specialization of II.4.1,
p. 301. Its intended use is the ordinary part of II.4.7, pp. 307–308.
The two-center calculation for the unit uses explicit hypotheses on
orbital integrals, as the original two-center argument concerns invariant
forms. This is a sufficient criterion.

## Compact values

`CompactValue S f z` asks for a finite linear combination $g$ of the compact
integrals in `LocalDeformation`, with a common bound on polynomial degrees.
It must agree with $f$ near one in general position and give $g(1)=z$.
Only $g$ has to take the value $z$ at one. `CompactValueStatement` gives
both the limit of $f$ within general position and a bound

$$
 |z-f(a)|\le C\left(\sum_j |a_j-1|_F\right)^e,\qquad C,e>0.
$$

Indeed, the compact outer integral reduces near one to logarithmic charts.
The estimate on each chart uses a common exponent for the degree bound,
so the finite linear combination has the same type of bound. The comparison
of the split parameter norm with the residue-normalized radius permits a
change of exponent. No Levi descent is needed for this analytic step.

## The second center

For $L\le R$, `RestrictedBases` gives signed basis formulas in the sense
of II.3.2, pp. 281–282 on the original and smaller centers. It includes the
explicit projection of root vectors, the sum of projected $\rho$ vectors,
and the character evaluations on nonzero restrictions. The original
formulas are needed only on contributing flats. `OrbitChartsStatement`
identifies the induced coefficient at every point $b$ of the smaller center
with the value of the supplied basis sum $k_R$ there,

$$
 \sum_B d_M^R(L,B)c_B(t(b))=k_R(b).
$$

For the local constancy calculation, `RestrictedAvoidanceStatement` uses
the restriction of a character to one of the specified smaller roots. Its
value is different from one in general position and different from minus
one near one in characteristic zero. This applies to the finitely many
characters in the relevant coefficient spaces.

`FlatData.OrbitCharts` asks for the shifted distribution pairs to lie in
the span from `ParabolicFaces`, for the slices of `UnitSpecialization`
on the second center, and for these character restrictions and signed bases.
It also asks for compact values of the deformations with coefficients $k_R$
on the induced generators. The coefficient identity and the limit statement
then give the required second limit with the original coefficients.
Together with equisingular descent on the pairs this yields `Specializes`.

## Reconstruction

`UnitGermsStatement` uses separation of constants, compact values for all
original deformations, `OrbitCharts` at each proper term, and preservation of
the geometric span on generators. The two limits of `UnitSpecialization`
then give `Descends`. The first-center bounds and linearity yield `Realizes`
for the top form in its specified Haar coordinates. The ordinary recursion
of `WeightedShift` gives the expansion for every distribution in the span,
with constant the unshifted value of that form. The conclusion includes
`CompactReduction` for reuse.

The criterion leaves open the geometric construction of the two lists of
roots and the projected vectors, the parabolic orbit and slice data, and
the changes of variables identifying the compact integrals including
their values at one. These requirements concern the given forms and their
actual orbital generators.
