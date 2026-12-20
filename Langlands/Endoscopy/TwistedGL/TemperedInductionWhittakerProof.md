# The Whittaker line of a normalized product of essentially tempered blocks

`Langlands.Endoscopy.TwistedGL.temperedInductionWhittaker` proves
`TemperedInductionWhittakerStatement`. For a $p$-adic field $F$ and a
nontrivial continuous unitary additive character $\psi$, consider the
normalized induction from the standard upper parabolic of the blocks
$\pi_i|\det|^{s_i}$, where each $\pi_i$ is irreducible and tempered.
The Whittaker functionals on the whole induction form a line for every
choice of $s_i\in\mathbb C$. The proof uses neither an ordering of the
exponents nor irreducibility of the induction.

## Proof

Write $N=r+1$ and the block sizes as $m_i+1$ using positivity. This
expresses the original shape as `succBlockShape m total`, where `total`
is the equality $\sum_i(m_i+1)=r+1$.

By `RankinSelberg.analyticTemperedWhittakerType`, each $\pi_i$ has
Whittaker type for the standard character attached to $\psi$.
The character $|\det|^{s_i}$ has open kernel by
`isOpen_ker_determinantComplexPower` and restricts to $1$ on the upper
unitriangular group by `determinantComplexPower_upperUnipotent`.
Thus `isOfWhittakerType_twist_iff` gives Whittaker type for the action
on each twisted block. This argument keeps the field and block carrier
universes independent.

Apply `RankinSelberg.normalizedProductWhittakerType` to these actions.
Its normalized product is definitionally the representation of
`NormalizedIntertwining.induced` because the latter applies the
normalized induction functor to precisely this family of twisted blocks.
The resulting Whittaker type includes a linear equivalence of the full
space of standard Whittaker functionals with $\mathbb C$.

Finally, `entrywiseCharacter_eq_standardCharacter` identifies the
character $u\mapsto\psi(\sum_{j=1}^{N-1}u_{j,j+1})$ in the statement
with this standard character. `IsOfWhittakerType.exists_ne_zero` gives
a functional $\Omega$ whose underlying linear map is nonzero. If
$\Omega$ were zero in the functional submodule, its underlying map
would also be zero. For every functional $\ell$ in that submodule,
`IsOfWhittakerType.eq_smul` now gives $a\in\mathbb C$ with
$\ell=a\Omega$.
