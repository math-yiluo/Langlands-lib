# Good primes for the middle-degree Galois representation

The theorem `harrisMiddleDegreeGoodPrimes` in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
`HarrisMiddleDegreeGoodPrimesStatement D`. Given a small level `U` and an admissible,
absolutely irreducible representation `π_f` of `G(𝔸_f)` over a number field `K`, it gives
a finite set of exceptional primes. At each prime `p₀` outside the set, `F` is unramified
and the level corresponding to `U` splits as `ch.level × K^{p₀}` for a standard unramified
chart `ch`. The representation `π_f` is equivalent to the tensor product of a smooth
representation of `G(ℚ_{p₀})` and a representation of `G(𝔸_f^{p₀})`, both over `K`.

The proof applies `KottwitzUnramified.exists_goodPrimes_factorization` to the ordinary
compact open level `inverseOpposite U.obj` and the algebraic closure of `K`. It supplies
`KottwitzUnramified.kottwitzGoodPrimesCofinite` for the finite exceptional sets and
`KottwitzUnramified.unramifiedChartHeckeCommutative` for the Hecke algebra of the chart.
The factorization theorem also uses a compact open level fixing a nonzero vector in
`π_f`. The exceptional set is the union of those for the two levels. At a prime outside
the union, the first level supplies the chart splitting in the conclusion. The chart at
the second level gives nonzero local fixed vectors and a commutative Hecke algebra, which
allow the tensor factorization over `K`. See
[KottwitzGoodPrimesFactorization](../../Unitary/KottwitzGoodPrimesFactorization.md).

The level conditions are Kottwitz's conditions (a) and (b) in *On the λ-adic
representations associated to some simple Shimura varieties* (1992), §1, printed
pp. 655–656 (`kottwitz-1992-lambda-adic-simple-shimura`). The factorization uses the
commutative-Hecke argument of Flath, *Decomposition of representations into tensor
products* (1979), printed pp. 179–181 (`flath-1979-tensor-products`), along with
descent of irreducibility and scalar endomorphisms from the algebraic closure.
