# Recovering the group action from the Lie action

`HarishChandraPair.HasTangentOneParameterSubgroups` says that each \(k\in K\)
can be written as \(\gamma(1)\), where \(\gamma\colon\mathbb R\to K\) is a
group homomorphism and the pair relates \(\gamma\) to a tangent \(X\).
The predicate uses the tangent relation of `HarishChandraPair`. Surjectivity
of the Lie group exponential of \(K\) implies the predicate when the pair
recognizes the exponential curves with their genuine tangents.

On a locally finite `IsGKModule` satisfying this condition,
`group_stable_of_lie_stable` proves that every Lie-stable subspace is
group-stable. Likewise, `intertwines_group_of_lie` proves that a linear
map intertwining the two Lie actions intertwines the group actions.

The proof uses the finite-dimensional span \(E\) of the \(K\)-orbit of an
individual vector. If a linear functional annihilates \(E\), its coefficient
along the subgroup is identically zero for an input in \(E\). Differentiating
at zero shows that the functional annihilates \(\pi(X)E\), so the annihilator
criterion gives \(\pi(X)E\subseteq E\). Translating the coefficient derivative
from zero to \(t\) gives
\[
  \frac{d}{dt}\ell\bigl(\rho(\gamma(t))u\bigr)
  =\ell\bigl(\rho(\gamma(t))\pi(X)u\bigr).
\]
On a finite-dimensional \(\pi(X)\)-stable domain the coefficient is thus a
row vector solving a constant-coefficient linear differential equation.
The proof applies `ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul`
to the following coefficients with zero initial value.

- For stability of \(S\), take the domain \(S\cap E\) and a functional
  annihilating \(S\). The coefficient remains zero at \(t=1\).
- For an intertwiner \(T\), take the domain \(E\) and the difference between
  the coefficients of \(T\rho(\gamma(t))\) and \(\sigma(\gamma(t))T\).
  Lie equivariance makes the two shifted derivatives use the same endomorphism
  of \(E\). All functionals on the target annihilate the difference at \(t=1\).

The hypotheses use the locally finite and differential conditions in
Knapp–Vogan, *Cohomological Induction and Unitary Representations* (1995),
(1.86), p. 75, as represented in `HarishChandraPair.IsGKModule`. The two
lemmas are derived directly from those conditions and linear ODE uniqueness.
