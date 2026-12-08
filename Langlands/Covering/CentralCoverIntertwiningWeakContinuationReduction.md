# Weak meromorphic continuation of covering intertwining operators

For Bernstein–Lapid §8.5 on a finite central covering, write
\(\psi_\lambda=M(w,\lambda)\phi\) and
\(\Phi_\lambda=m_Q(\pi(-))^{-w\lambda} C_Q E(\phi,\lambda)\).
Here \(C_Q\) integrates over the rational quotient of the unipotent
radical of \(Q\), with representatives acting through its given lift.
`CoverIntertwiningConstantTermDifferenceStatement` says that for each
set of intertwining data there are a point \(t\) of the covering, a
polynomial \(f\), and finitely many entire functions \(r_j\) on the
parameter space. For all sufficiently regular parameters, left
translation \(T\) by \(t\) satisfies
\[
f(T)\psi_\lambda=0,\qquad
\prod_j(T-r_j(\lambda))(\Phi_\lambda-\psi_\lambda)=0.
\]
There is a parameter at which every \(f(r_j(\lambda))\) is nonzero.

`coverIntertwiningWeakMeromorphicContinuation_of_difference` proves
that this difference identity and Fréchet-valued continuation of
Eisenstein series imply weak continuation of the covering intertwining
operators. This is the covering form of the recovery argument of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§8.5, pp. 224–225.

The proof uses the generic polynomial identity
`aeval_recoveryPolynomial`. The recovery polynomial
\(\prod_j(f(r_j(\lambda))-f(X))\) applied to the twisted constant term
gives \(\bigl(\prod_j f(r_j(\lambda))\bigr)\psi_\lambda\) on the regular
region. The coefficients of the recovery polynomial and the height twist
are entire. The normalized constant term of the continued series is
locally meromorphic with a common scalar denominator for all evaluation
points. This follows by applying
`UniformGrowthFrechetSpace.constantTermEvaluation` to the local
Fréchet-valued data, using compactness of the rational quotient.

The proof combines these evaluations at the finitely many translates
needed for the recovery polynomial and divides by
\(\prod_j f(r_j(\lambda))\) off its zero set. On the regular region the
family is assigned the actual intertwining integral. The polynomial
identity proves agreement with the recovered family on the open dense
domain of holomorphy. For a representation of rank zero the projection
group has one adelic point, so both height twists are identically one
and the intertwining integral is constant in the parameter.
