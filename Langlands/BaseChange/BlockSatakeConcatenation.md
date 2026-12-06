# Satake values through block constant terms and concatenated spectra

Let `F` be a `p`-adic field with its canonical topology. Fix a standard block parabolic of
`GL(t + 1, F)` with blocks of sizes `m i + 1`.

`exists_eulerPolynomial_eq_prod` concatenates block spectra. For spectra `s i` of the blocks,
some spectrum of rank `t + 1` has the product of the Euler polynomials of the `s i` as its
Euler polynomial. The proof lifts each `s i` to a tuple and reads the tuples along the
standard block numbering `indexEquiv`. The Euler polynomial of a tuple is the product of its
linear factors, so a product over the total rank becomes a double product over blocks and
positions.

`BlockSatakeConcatenationStatement` states the following for a test `f` in the spherical
Hecke algebra. There are finitely many spherical tests `α j i` on the blocks with two
properties.

- The normalized constant term of `f` along the parabolic is `L ↦ ∑ j, ∏ i, α j i (L i)`.
- Let `ω` be the Satake character at a spectrum `σ`, and let `ωM i` be the Satake character
  of block `i` at a spectrum `s i`. If the Euler polynomial of `σ` is the product of the
  Euler polynomials of the `s i`, then `ω f = ∑ j, ∏ i, ωM i (α j i)`.

The block tests are chosen before the spectra. `blockSatakeConcatenation` proves the
statement for every spherical test.

The proof takes the block tests of `exists_normalizedConstantTerm_satakeExpansion`. Given the
spectra, it lifts each `s i` to a tuple and concatenates the tuples along the block numbering.
The concatenated tuple has the Euler polynomial of `σ`. Euler polynomials determine spectra
(`Eigenvalues.eulerPolynomial_injective`), so its spectrum is `σ`. Its restriction to each
block is the tuple of that block. The Satake identity of
`exists_normalizedConstantTerm_satakeExpansion` then applies to `ω` and the `ωM i`.

At a place where a cyclic extension of degree `d` splits completely, the induced Euler
polynomial of a cuspidal spectrum over the extension is the product of its Euler polynomials
at the `d` places above. With `d` blocks of equal size, this statement computes the Satake
value at that induced spectrum through the block tests. The block tests are the local factors
of the upper tests given by constant terms, as in Henniart–Herb, *Automorphic Induction for
GL(n)*, §§7.8 and 8.10.
