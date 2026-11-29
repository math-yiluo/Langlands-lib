# Orbital integrals on a slice with fixed quotient measures

`FixedQuotientSliceTransferStatement` asks for a single descended Schwartz–Bruhat test
on a subalgebra for each ambient test. For each point of the slice, suppose the ambient
and slice orbit maps factor through the respective fixed quotients. The factorization
agrees with unit conjugation on representatives. Whenever all tests are integrable on
the slice orbit with the given measure, the ambient test is integrable on the ambient
orbit and the two orbital integrals agree.

`fixedQuotientSliceTransfer_of_principalAveraging` proves the comparison under the
following hypotheses. The slice `U` is clopen in the subalgebra `B` and is invariant
under conjugation by the units of `B`: if `y ∈ U` and `h ∈ Bˣ` then `h y h⁻¹ ∈ U`. The
saturation of `U` under conjugation by the ambient units is clopen in `A`. The ambient
algebra is Hausdorff and both unit groups are locally compact and second countable
with their Borel structures. The stabilizer subgroups `S ≤ Aˣ` and `T ≤ Bˣ` are closed
and carry Borel structures, as do the two quotients. The ambient Haar measure is
inversion invariant, each quotient measure is compatible with the Haar measure of its
unit group and the right-invariant Haar measure of its stabilizer, the two stabilizer
Haar measures have the same pushforward to the ambient unit group, and the ambient
stabilizer Haar measure is regular. Finally a surjective linear map `P` from tests on
`Aˣ × U` to tests on the saturation is given whose value at `g y g⁻¹`, for `g ∈ Aˣ`
and `y ∈ U`, is the integral of `a (g h, h⁻¹ y h)` over `h ∈ Bˣ` against the chosen
Haar measure of `Bˣ`. The invariance of `U` is what makes `h⁻¹ y h` a point of `U`
in this fiber integral, and it also keeps the slice orbit of a point of `U` inside `U`.

The proof chooses one preimage under `P` of the restriction of the ambient test to the
saturation, integrates this preimage in the ambient unit coordinate, and extends the
result by zero from the slice. Since the slice orbit of a point of `U` stays in `U`,
the integrability assumption for tests on `B` gives integrability for all tests on
`U`. The product normalizing identity applies at each slice point because the same
stabilizer measures and the same principal averaging operation enter its fiber
identity. It gives both integrability and the equality of integrals with this single
descended test.

The orbital comparison is a form of the semisimple descent step of Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups* (notes by DeBacker and
Sally, 1999), §3.3, proof of Lemma 3.9, pp. 23–24. It uses principal product integration on a clopen
slice of an associative algebra and keeps the two quotient measures fixed as the
parameter varies.
