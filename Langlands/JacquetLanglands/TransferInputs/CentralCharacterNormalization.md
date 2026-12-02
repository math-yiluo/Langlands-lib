# Unramified normalization to a finite-order central character

`exists_unramified_mul_pow_finite_order` takes a unitary character `ω` of the units of a
nonarchimedean local field, with open kernel, and a positive integer `n`. It produces a
unitary character `χ` with open kernel, trivial on the integral units, for which `ω χⁿ`
has finite order.

`exists_unramified_normalization_to_finite_order` performs the same construction for
every character with open kernel. Choose a uniformizer `ϖ` and an `n`-th root of
`ω(ϖ)⁻¹`. Raising the root to the integer valuation gives the unramified character
`χ`. The correction `ω χⁿ` is trivial at `ϖ`. Its restriction to the integral units
has open kernel of finite index by compactness. A power killing that quotient also
kills the whole character, since every field unit is a product of an integral unit
and a power of `ϖ`. When `ω` is unitary, the root has norm one and `χ` is unitary as well.

The scalar restricted reduced norm of a division algebra of degree `n` is the `n`-th
power on the field units. This normalization therefore permits the use of finite-order
character prescription in the globalization in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §B.1.g (printed pp. 81–82).
The finite-order global prescription is Artin–Tate, *Class Field Theory*, Chapter X,
§2, Theorem 5 (printed p. 80).
