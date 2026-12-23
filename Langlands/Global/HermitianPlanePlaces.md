# The summand at the rational primes dividing the level

`planeLevelPlaces n` is the inverse image of `n.primeFactors` under the
map sending a finite place of the rationals to its prime generator. The
map is injective by `Rat.HeightOneSpectrum.primesEquiv`. For nonzero $n$
the set contains a given finite set $S$ as soon as the product of primes
in $S$ divides $n$. Write $e$ for the projector on `planeLevelPlaces n`.

* Away from these places $n$ is a unit in the completed integer ring,
since it has nonzero image under `CompletionResidue.adicResidueZModEquiv`.
Use the inverse at such places and zero elsewhere in
`integralFiniteAdelesProductEquiv`. This expresses $1-e$ as $n$ times an
integral adele. In particular the projection of a completed stable order
$O$ onto the complementary summand lies in $nO$.
* For $4\mid n$, write $n=4k$. Each prime dividing $n$ divides $2k$.
The product $N$ of the distinct primes in `planeLevelPlaces n` therefore
divides $2k$ by `Nat.prod_primeFactors_dvd`. Thus $2N\mid n$, so
`frameOrderLevel_of_dvd` applies with coefficient one and denominator
one. The projected powers of $N$ contract by
`tendsto_framePlaceProjector_pow`. The resulting compact filtration
gives `HasPlanePivot e (adelicFrameOrder Λ n)` by
`IsFrameFiltrationAt.planePivot`.
