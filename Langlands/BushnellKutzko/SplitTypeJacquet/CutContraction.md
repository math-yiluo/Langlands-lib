# Units acting on one side of an idempotent

For an idempotent `ε` and a unit `c` commuting with it, `cutUnit` has
value `c ε + (1 - ε)` and inverse `c⁻¹ ε + (1 - ε)`. Conjugation
multiplies the upper corner on the left by `c` and the lower corner
on the right by `c⁻¹`. For a Levi element, it conjugates the first
diagonal corner by `c` and fixes the second.

`isTypeContraction_cutUnit` uses a lattice chain with order `𝔄`, a
subalgebra `R ⊆ 𝔄` containing `ε` and `c`, and the subgroup
`J = U(𝔄) ∩ R`. The off-diagonal corners of `𝔄` are assumed to
lie in the first filtration term. The lattice Iwahori factorization
then gives the upper, Levi and lower factors of `J`. Conjugation by
`c` and by `c⁻¹` is assumed to preserve `R`, giving the two Levi
inclusions. The corner formulas and multiplication by `c ∈ R`
give the forward upper and backward lower inclusions for the
intersection with `J`. The same formulas preserve the ambient
unipotent groups in the directions required by `IsTypeContraction`.

The calculation abstracts the Iwahori conjugation by a uniformizer
on one block in Bushnell and Kutzko (1993), Lemma (8.3.10), printed
pp. 294–295.
