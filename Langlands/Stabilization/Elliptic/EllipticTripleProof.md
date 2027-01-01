# Elliptic comparison with a section of the endoscopic extension

`ellipticTriple` proves [EllipticTripleStatement](EllipticTriple.md), the split
case of the comparison in Kottwitz, *Stable trace formula: cuspidal tempered
terms* (1984), §§7.1–7.6, pp. 629–631. Here “split” refers to a continuous
homomorphic section of the endoscopic extension over the absolute Galois
group. The group over the number field that realizes the datum is quasi-split.

Fix a quasi-split ambient group over a number field `F` with a dual model in
`L`. Apply [galoisEllipticTriple](GaloisTripleProof.md) with these hypotheses.
For a split datum `D`, the general comparison gives finiteness of the outer
automorphism group of `D.toGalois`. The isomorphism `ExtensionDatum.splitOut`
transfers finiteness to `D.D.Out`.

## Realization on the given extension

The general existence conclusion allows a separate matrix L-group with the
prescribed outer action. A split triple requires a dual model on the given
subgroup `D.D.group` itself. We therefore apply `quasiSplitRealization` directly
to this subgroup.

Passing to `D.toGalois` leaves the subgroup and its identity fibre unchanged.
`ExtensionDatum.dual_structure` applies the semisimple centralizer theorem
with the ambient dual model. It gives connectedness, algebraicity and the
absence of nontrivial normal unipotent subgroups for this fibre. The extension
is closed by `ExtensionDatum.isClosed_group`. Finally, `D.D.split` gives a
continuous homomorphism `c` into the product with `c(σ)` in the subgroup
and second coordinate `σ`. Its first coordinate `s` is a continuous
homomorphism and `(s(σ), σ) = c(σ)`. These are the required section data.
The resulting quasi-split group and dual model give a triple whose datum is
`D` by construction.

## Comparing two split triples

For split triples `A` and `B`, apply the general comparison to `A.toGalois`
and `B.toGalois`. The equivalences `EllipticDatum.toGalois_isIso_iff` and
`EllipticTriple.toGalois_realizes_iff` preserve the specified matrix `x` and
give a realizing `F`-isomorphism. For two realizations of `x` and `x'`,
`EllipticTriple.toGalois_innerRelated_iff` identifies the inner relation and
`EllipticTriple.toGalois_outKernel` identifies the target kernel. Thus the
realizations are inner related exactly when `x' * x⁻¹ ∈ B.D.outKernel`.
