# The spherical model of the tame Kazhdan–Patterson cover

The module realizes `CoverSphericalModel` for the rank \(m+1\) Kazhdan–Patterson
extension. It takes the diagonal cocycle formula, a normalized integral
splitting, and a center character that extends a faithful coefficient
character and is trivial on the lifted integral subgroup wherever they
intersect. The tame hypothesis is \(|n|_F=1\).

`kpSphericalIntegralLift` uses the equality between the image of
\(\mathrm{GL}_{m+1}(\mathcal O_F)\) and the subgroup defined by integral
entries of a matrix and its inverse. `kpSphericalLowerLift` transports the
upper unipotent splitting by the long permutation matrix. This construction
gives the conjugation and integral compatibility identities used in the model.
`kpSphericalTorus` takes a lattice vector \(b\) to the distinguished section
over \(\operatorname{diag}(\varpi^{n b_i})\).

For Proposition 3.2, let \(d_i=\varpi^{\lambda_i}\) and write
\(A=(2c+1)\sum_i\lambda_i\). If a lift of \(\operatorname{diag}(d)\) commutes
with all integral diagonal lifts, the commutator formula applied to a unit
in the \(i\)-th coordinate gives
\(H(\varpi^{A-\lambda_i},u)=1\) for every integral unit \(u\). Tame Hilbert
orthogonality then gives \(n\mid A-\lambda_i\). These divisibilities place
\(d\) in the radical of the full diagonal commutator pairing and express
\(d\) as \((\varpi^{n b_i})_i\) times the scalar tuple \((\varpi^A)_i\).
The scalar tuple is itself in the diagonal radical, so the quotient of
the original lift by the lattice lift is central in the whole extension.
If an integral diagonal lift has a nontrivial commutator with the original
lift, that commutator belongs to the coefficient group. Faithfulness makes
its character value distinct from one.

`kpCoverSphericalModel` assembles these splittings and the diagonal
dichotomy. This is the group-theoretic input to the spherical vector
construction and the support of the genuine spherical functions.

## Reference

David Kazhdan and S. J. Patterson, *Towards a generalized Shimura
correspondence*, Advances in Mathematics 60 (1986), 161–234, §3,
Proposition 3.2.
