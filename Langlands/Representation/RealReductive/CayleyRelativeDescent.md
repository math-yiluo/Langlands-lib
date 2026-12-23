# Relative parity and induction in stages

Take a `RelativeCorootFamily` for the inducing pair `S`. For each selected
root, `HasRelativeParity` asks for its coroot sign in the zero Levi of `S`
and a nonzero eigenvector in the inducing representation with eigenvalue
`relativeParitySign`. Each sign can use its own vector.

For any coroot coarsening `P`, `hasReducingFamily` gives a reducing family
in the component pair of the inner parabolic under four assumptions.

* The original representation satisfies `HasRelativeParity`.
* Its discrete-series vector in the sense of `HasSeriesVector` is the compact
  vector in the family.
* The exponent vanishes on each selected coroot.
* The proper initial segments of the restricted family have connected
  centralizers in the identity component of the zero Levi of `P`.

The proof uses `CayleyRelativeFamily`. The restricted coroot sign belongs to
the component pair's zero Levi by the coefficient group equivalence. Its
image is the original sign, so the same eigenvector works by the parity sign
identity. The parameter vector transfers by `HasSeriesVector.pullbackAlong`
for the open inclusion of the inner component coefficient group. The ambient
vector is unchanged, and `IsCorootCoarsening.innerParameter_eq_zero` gives
the zero inner exponent.

For a positive family length $m$, `hasFineInductionSum_of_coarsening` applies
this result to imaginary induction of an irreducible discrete series on full
real points. Assume the zero Levi of `P` is connected and either its Levi
subgroup is the whole group or the complex finrank of the original commutant
is at most $2^m$. The Cartan and the coroot coarsening give cuspidality for
both pairs. The theorem `hasFineInductionSum_of_zeroLeviComponentFamily`
then gives a fine induction sum of length $2^m$ in the original chamber.
