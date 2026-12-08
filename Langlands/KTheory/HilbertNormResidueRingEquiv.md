# The Hilbert symbol along homeomorphic ring isomorphisms of local fields

This module is an internal tool. It proves the naturality of the arithmetic
Hilbert norm-residue symbol `KTheory.hilbertNormResidue` under a ring
isomorphism `e : F ≃+* F'` of nonarchimedean local fields that is a
homeomorphism: for units `a`, `b` of `F`,

`hilbertNormResidue hζ' (e a) (e b) = e (hilbertNormResidue hζ a b)`,

where on the right `e` acts on `n`-th roots of unity through Mathlib's
`MulEquiv.restrictRootsOfUnity` (`hilbertNormResidue_ringEquiv`). The pairing
form `hilbertNormResiduePairing_ringEquiv` says the same for
`KTheory.hilbertNormResiduePairing`. The fields may lie in different universes;
the hypotheses `hζ`, `hζ'` give primitive `n`-th roots of unity in `F` and `F'`.
This is the invariance of the Hilbert symbol under isomorphisms of local
fields, a consequence of the naturality of the local Artin map; no source is
cited for it.

## Proof

Let `R` be the radical field `radicalField F n b` and `ρ` the chosen root of
`X ^ n - b` in `R`; `R / F` is finite abelian
(`isAbelianGalois_radicalField`). Make `F'` an `F`-algebra through `e` and `R`
an `F'`-algebra through `e.symm` followed by `algebraMap F R`. Then
`F → F' → R` is a scalar tower, so `R / F'` is finite
(`Module.Finite.of_restrictScalars_finite`) and abelian
(`IsAbelianGalois.tower_top`), and `ρ ^ n = e b` in the `F'`-algebra `R`.

The semilinear naturality of the NYLL Artin map,
`LocalClassFieldTheory.Universe.abelianLocalArtinMonoidHom_semilinear_action`,
applied with the identity of `R` over `e`, needs the valuation compatibility
`LocalField.semilinearValuationCompatible`, and shows that the Artin
automorphisms of `a⁻¹` over `F` and of `e a⁻¹` over `F'` agree on `ρ`. The
arithmetic Artin map `arithmeticFiniteArtin` is the NYLL map at the inverse
unit, so the arithmetic automorphisms `σ` of `a` and `σ'` of `e a` agree on `ρ`.

By `hilbertNormResidue_eq_kummerCharacter` (any finite abelian extension
containing an `n`-th root may be used) and `algebraMap_kummerCharacter`, both
symbols map into `R` as the same quotient `σ ρ / ρ = σ' ρ / ρ`. As
`algebraMap F' R (e c) = algebraMap F R c`, the injectivity of
`algebraMap F' R` gives the equality.
