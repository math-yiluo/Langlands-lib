# Lengths of matrix rings and their finite products

The length of a ring as a left module over itself (`Module.length R R`) is used to measure the
split rank of a semisimple algebra. This module computes it for finite products of matrix rings
over division rings.

## Main theorems

- `length_eq_of_bijective_semilinear`: a bijective semilinear map along a surjective ring
  homomorphism preserves length.
- `Langlands.Shimura.length_self_eq_of_ringEquiv`: isomorphic rings have the same length over themselves.
- `length_self_pi`: the length of a finite product of rings over itself is the sum of the lengths
  of the factors.
- `length_end_pi`: the endomorphism ring of an `m`-dimensional coordinate space over a division
  ring has length `m` over itself.
- `length_matrix`: `M_m(D)` has length `m` over itself, for a division ring `D`.
- `length_toNat_eq_sum`: a ring isomorphic to a finite product `∏ᵢ Bᵢ` with `Bᵢ ≅ M_{mᵢ}(Dᵢ)` and
  `mᵢ ≠ 0` has length `∑ᵢ mᵢ` (as a natural number, `(Module.length R R).toNat`).

## Proofs

Submodules correspond under a bijective semilinear map, so lengths agree. A finite product of
rings is, as a module over itself, the direct sum of the factors, each a module over the product
through its projection, and length is additive over finite direct sums. `M_m(D)` is the
endomorphism ring of the free module `(Dᵐᵒᵖ)ᵐ`, and as a module over itself it is the direct sum
of the `m` column modules, each isomorphic to the simple module `(Dᵐᵒᵖ)ᵐ`.

## Origin

Standard ring theory: `M_m(D)` is semisimple with `m` simple summands (Wedderburn), and length is
additive on direct sums (Jordan–Hölder).
