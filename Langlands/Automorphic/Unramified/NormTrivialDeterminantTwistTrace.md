# Local traces under norm-trivial determinant twists

The imported theorem `Langlands.Global.HeckeCharacter.finiteComponent_tensorUnitNorm_eq_one` shows that the finite component of a Hecke
character trivial on idele-class norms is trivial on the norms of units of the completed tensor
algebra. The proof identifies the algebra with the product of completions via
`completedTensorComparison` and uses `norm_pi` to express the scalar norm as the product of the
local field norms. For each factor, `ideleClassNorm_ofAdicCompletion` computes the idele-class
norm of the class of an idele supported there. Applying the global triviality hypothesis to
this idele class gives the desired local triviality. The two number fields may have independent
universe parameters.

`distribution_eq_of_normTrivialDeterminantTwist` takes two cuspidal operator realizations related
by a finite-order determinant twist, with supplied presentations and irreducible admissible
components at a finite place. The canonical twisted presentation is transported to the second
realization. The local isomorphism-class comparison for this transport identifies its local
component with the determinant twist. Irreducibility allows
`CuspidalSpectralPresentation.nonempty_localComponent_equiv` to compare that transported
component with the component of the supplied second presentation.

The equality uses one Haar measure μ throughout. Under the resulting representation equivalence,
`Character.distribution_eq_of_equivariant` identifies the second trace with the trace of the
local twist for μ. The identity-intertwiner specialization of `twistedDistribution_twist_eq_comp`
then evaluates the original distribution for μ on the test multiplied by the local determinant
character. The norm computation and `finiteLocalDeterminant_eq_finiteComponent_det` show that
this multiplier is one wherever the test is nonzero. Thus the weighted test equals the original
test and the two integrated traces agree with the supplied normalization.

This is the determinant-twist calculation in Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3(b), printed p. 57,
following the description of the global fibre in Chapter 3, Theorem 3.1, printed p. 201.
