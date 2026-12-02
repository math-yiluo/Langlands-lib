# Maximal simple types in supercuspidal classes

The theorem `supercuspidalClassMaximalType` passes from exhaustion and maximality for
representations to the class-space formulation `SupercuspidalClassMaximalTypeStatement`. It uses
the canonical topology and valuation of `K : PadicField p` and the induced
topology on `GL_{k+1}(K)`. The field, supercuspidal representative and type
carriers have independent universes `uK`, `uV` and `uT`.

For the additive character, take a nontrivial continuous unitary character `χ` and let
`d` be its conductor index. The lattice at index `j` is `ϖ⁻ʲ 𝒪_K`. The character
`x ↦ χ(ϖ⁻⁽ᵈ⁺¹⁾ x)`, viewed as complex-valued, is trivial on the maximal ideal
because multiplication carries it into the conductor lattice. It is nontrivial on
`𝒪_K` because multiplication carries `𝒪_K` onto the lattice at index `d + 1`,
the first larger lattice.

Choose a representative `A` of the supercuspidal class. Apply
`supercuspidalSimpleTypeExistence` to `A.obj` with the shifted character and choose
the carrier of the resulting type in `Type uT`. Extract the data exhibiting the
type with `isGLSimpleType_iff`. The theorem `supercuspidalSimpleTypeMaximality` gives
period one for the attached centralizer order in the positive-depth case and for the
original lattice chain in the level-zero case.

In the positive-depth case the original lattice-chain period is positive and divides
`k + 1` by `LatticeChain.period_dvd_finrank_of_isPrincipalOrder`. The positive stratum
level follows from `S.r = 0` and `S.r < S.n`. The same data and pair then witness
membership in `glMaximalSimpleTypesAt`. In the level-zero case the period-one data
witness membership in `glMaximalLevelZeroSimpleTypes`. In both cases `A` and the
containment map give `SupercuspidalClassContainsType`.

## Sources

- C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
  subgroups* (1993), §1.1, p. 19 for the character convention, (8.4.1), p. 297 for
  exhaustion, and (6.2.1), p. 202 and p. 204 for maximality. Literature ID
  `bushnell-kutzko-1993-admissible-dual-gln`,
  SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
- C. J. Bushnell and P. C. Kutzko, *Simple types in GL(N): computing conjugacy
  classes* (1994), §3, p. 126 for divisibility of the principal order period.
  Literature ID `bushnell-kutzko-1994-simple-types-conjugacy-classes`,
  SHA-256 `fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`.
