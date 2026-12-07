# Intertwiners for the rank-two ball action and its exchange twist

Let `wt : Fin 2 → ℤ` be antitone, and suppose the place set `I` consists of `d` alone.
Write `π` for `harrisBallDiscreteSeries wt hwt` and `θ` for conjugation by
`harrisExchangeSimilitude hplace`. The theorem
`exists_harrisBallDiscreteSeries_exchange_rigid` constructs a compact element `k₀`
such that a bounded complex-linear map `A` satisfying
`A * π k₀ = π (θ k₀) * A` is zero.

The proof uses the polynomial grading of the ball model. The Levi block formula
`ballLeviDualAction_apply_block` gives `ballLeviDualAction_phase`, which computes
the fiber action of the phase matrix as multiplication by `u ^ k`, where `k`
is the weight of the last coordinate. In rank two the phase matrix is
`diag(1, u)`. Choose a complex unit `u` of modulus one with injective natural
powers using `exists_unit_phase_injective_pow`. Its integer powers are also
injective, by reducing an exponent to its nonnegative or negative case.
The compact matrix map lifts `diag(1, u)` to `k₀`, and
`ballPolynomialDegree_eq_eigenspace` gives the eigenvalue `u ^ (k + n)` of `π k₀`
on the homogeneous degree `n`. Here `k = wt 0 + 1`.

The exchange matrix swaps the two diagonal entries, so `(θ k₀) * k₀` has
scalar matrix `u • 1` at `d`. The ball action on this scalar is multiplication
by `u ^ (wt 0 + wt 1)`, by `harrisBallDiscreteSeries_scalar`. Consequently the
eigenvalue of `π (θ k₀)` on degree `n'` is
`u ^ (wt 0 + wt 1 - k - n')`. The antitone weight gives `wt 1 ≤ wt 0`, so the
difference of the twisted and untwisted exponents is
`wt 1 - wt 0 - 2 - n - n'`, which is strictly negative. The eigenvalues
are therefore distinct.

For `v` of degree `n`, the intertwining identity makes `A v` an eigenvector
of `π (θ k₀)` with the untwisted eigenvalue. Preservation of the inner
product by `π (θ k₀)` forces `⟪A v, y⟫ = 0` for every homogeneous `y`
since the product of the conjugate of the first eigenvalue and the second
eigenvalue differs from one. The homogeneous polynomials have dense span by
`topologicalClosure_iSup_ballPolynomialDegree`. Continuity first gives
`⟪A v, A v⟫ = 0` and hence `A v = 0` on each degree, then gives `A = 0`.

## Tensor action

`harrisCompactTensorExchangeIntertwiners` is the complex subspace of
bounded maps that intertwine the tensor action with its exchange twist at
every group element. It is closed under addition and scalar multiplication
because composition of bounded linear maps is bilinear.

The equation `harrisCompactPlaceAction_eq_one_of_singlePlace` follows because
the tuple of coordinates away from `d` is indexed by the empty set. The
highest-weight homomorphism sends the identity tuple to the identity, and
the compact-place change of basis fixes that identity.

`eq_zero_of_mul_indexedMatrixTensorOperator_one` takes each matrix entry of a
bounded operator between the finite Hilbert products using the coordinate
inclusions and projections. If the operator intertwines `1 ⊗ S₁` with
`1 ⊗ S₂`, each entry intertwines `S₁` with `S₂`. The hypothesis kills each
entry, and the sum of inclusions composed with projections is the identity.
Applying this lemma at `k₀` proves
`harrisCompactTensorDiscreteSeries_exchange_rigid`. Consequently
`harrisCompactTensorExchangeIntertwiners_eq_bot` identifies the subspace with
the zero subspace.
