# Both normalized Borel actions from one inducing torus

The two rank-one models in the nonarchimedean reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3 and §2.7, use a normalized induced section on each side of a Weyl operator. This module verifies the two covariance laws from a single eigenvalue on the inducing representation.

`RootTorus` requires the diagonal to lie in the Levi, the radical to be unimodular and the positive half modulus on the diagonal to equal the normalized absolute value. `Eigen` specifies the action seen by the inducing functional before normalization. `normalized` projects a product of the diagonal and a radical element to the Levi. The half character is trivial on the radical and adds one to the exponent on the diagonal. `transport` pulls the eigenvalue back through the Levi equivalence of a lift.

In `split_pair` the representative in the intertwining chart is the inverse of the one on the Jacquet cell. Conjugation on the diagonal inverts its argument. The two characters are therefore $\eta$ and $\eta^{-1}$ and the normalized exponents are $s+1$ and $1-s$.

In `unitary_pair` the diagonal parameter becomes $\bar a^{-1}$. Conjugation preserves the normalized absolute value, and
$\bar a^{-1}/a^{-1}=a/\bar a$. Thus the first character is reflected while the middle character still sees the inverse of the same ratio. The resulting `UnitaryWeight` laws include the central coordinate of the unipotent radical.

The measured chart supplies the lift and the inclusion into the target radical. The source radical inclusion and the geometric `RootTorus` hypotheses on both sides remain inputs. The two lemmas give precisely the pairs of weight laws used by `SplitModels` and `UnitaryModels`.
