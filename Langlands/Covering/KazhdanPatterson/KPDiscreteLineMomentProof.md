# Cancellation of continuous lines in spherical moments

`kpDiscreteLineMoment` proves `KPDiscreteLineMomentStatement`. The signed mixed-word expansion and its convergence are hypotheses. The result retains the same discrete coefficients, including the auxiliary terms away from the prescribed system.

## Spherical insertions

The empty word supplies summability of the discrete coefficients. Together with the line trace, the word identities give `RankTwoMoments.LineMoments` with distinguished scalar zero. After inserting a finite tensor of spherical tests, `LineMoments.insertions` leaves one free spherical test at a chosen outside place. This place may already occur in the tensor.

Use the normalized squared distance in trace and determinant to the reference pair at the free place. The radius in `KPRankTwoSelbergLines` bounds the squared distance for the discrete terms and the unitary lines. Hermitian symmetry realizes complex conjugates by adjoints. Hence `kpHeckeDistance_bound` gives a polynomial bound with a nonatomic majorant for the continuous discrepancy. `KPSphericalPolynomialBound.hasSum` gives a discrete sum of zero after the original insertions.

## Characters

The abstract moment condition lets us choose the spherical algebras. We use the same rank-two algebra over one finite completion of the rationals at every slot. Its normalized generators evaluate to trace and determinant, so it tests the given pairs independently of the field used to present the algebra.

Each mixed word is bounded over the discrete indices by the placewise trace bounds and the unit modulus of the determinants. Each also has the reference value on the distinguished indices. These two properties are preserved by linear combinations, so `spherical_tests` applied to a singleton gives both for every local spherical test. The two generators detect any differing pair of invariants among the auxiliary terms. Finally `eval_star` realizes conjugation on all character values.
