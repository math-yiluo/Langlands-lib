# Galois representations of cohomological transfers on every datum

`harrisCohomologicalTransferGaloisEveryDatum` proves the
[every-datum statement](HarrisCohomologicalTransferGaloisStatement.md)
by the index reduction.
For a datum of rank \(r+1\), the pointwise hypotheses include the division
condition and either \(3\le r+1\) or a real place other than the distinguished
one. Given a transfer with the stated level invariants and cohomological
occurrence, each \(\ell\) and comparison isomorphism give a positive
multiplicity \(a\) and an associated Galois representation of rank \(a(r+1)\).
The argument takes the transfer and its occurrence as given.

## Regular matching

The [regular spherical fundamental lemma](../../../BaseChange/Unitary/SimilitudeRegularFundamentalLemmaProof.md)
and its [unit version](../../../BaseChange/Unitary/SimilitudeRegularUnitFundamentalLemmaProof.md)
provide the two inputs to `regularSimilitudeFundamentalLemmaOfCore`.
The proof of `regularMatching` takes the spherical component of the resulting
pair on the common multiplier chart. The implication
`regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz` then gives regular
stable orbital matching for Kottwitz's tests on all the required charts.

## The index reduction

The proof specializes the level purity, regular-support automorphic isolation
and real index test theorems at each datum. It applies the
[index reduction](HarrisCohomologicalTransferIndexGaloisReductionProof.md)
to division CM representability, the
[regular-support Lefschetz–automorphic trace identity](HarrisTaylorCMKottwitzRegularLefschetzProof.md)
on every datum, these three results, regular matching, the bounded graded isolated trace
theorem and algebraic closure normalization. The geometric universe
parameters are both zero. The normalization takes the representation
to the prescribed universe `uV`.

Finally the [admissible-signature implication](HarrisCohomologicalTransferGaloisEveryDatumOfAdmissibleSignature.md)
uses the signature hypothesis of the pointwise statement to supply the
outer signature restriction in the conclusion of the index reduction.
This yields the result for every datum with the original pointwise hypotheses.
