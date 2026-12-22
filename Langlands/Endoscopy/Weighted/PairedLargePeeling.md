# Reduction to peeling with a regular pair at infinity

`PairedCut.splitting` equips the full interval of invariant cuts above the
first Levi with the fixed flats of the invariant frame. The paired cuts
supply the adapted systems on both sides as in `PairedInterval.adapted`.

For a splitting $S$, `S.PeelingAt F` specifies a geometric input over the
field $F$. Given a matched pair of regular split Cartan values over its
residue field and normalized families at paired integral regular parameters,
it asks for `S.Peels` on the two vectors of positive row values. This includes
ordinary splitting on the partition, stable comparisons on the whole and
removed blocks with the prescribed lattice factors, a nonzero bottom value
on the removed block, and identification of the retained ordinary values.
The split values encode the regular pair used at infinity. Their role here is
to delimit the fields over which the block comparison is required.

## Descent

`PairedAt.of_large_peeling` deduces the equality at one pair of integral
regular parameters from this input at sufficiently large unramified stages.
It assumes the good characteristic condition, unramified families and the
original matching of measures. It does not prove the geometric input.

Multiply the order of the finite Galois quotient and both row periods to
obtain $m$. The stages `UnramifiedStage.atIndex` have degree one modulo
$m$, and degree $\ell^{2\varphi(m)}$ at all sufficiently large primes
$\ell$. The good characteristic condition gives invertibility of both Weyl
group orders. Obtain simultaneous scalar realizations of both families over
each stage by `StableLieFamily.scalarRows_nonempty`. Their positive row
values descend by `StableLieFamily.positiveRow_descent`.

The residue sizes eventually exceed both the specified bound and the number
of roots on the first side. The residue field has the original characteristic,
so `InfinityCartan.paired` supplies the split pair. The canonical parameter
lifts preserve integrality. The common map of separable closures preserves
the defining evaluation equalities of `PairedPoint` and sends the original
toral representatives to representatives of these lifts. Thus the block
input gives peeling at all sufficiently large prime indices.
`PairedAt.of_prime_peeling` applies cancellation and prime descent and uses
the original matched Haar measures to recover the stated stable equality.
