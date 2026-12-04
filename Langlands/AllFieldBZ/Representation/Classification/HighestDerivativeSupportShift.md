# Cuspidal support of a highest derivative

`highestDerivativeSupportShift` starts with `glSupercuspidalEmbedding`
to embed the actual irreducible representation into a normalized
supercuspidal product. By `glSupercuspidalSupportUniqueness`, the chosen
product enumerates the prescribed support. Restriction to the mirabolic
subgroup preserves the injection, and
`mirabolicDerivativeOfOrder_restriction` identifies its derivative with the
positive-order general-linear derivative. The theorem
`cuspidalProductMirabolicSupportShift` then bounds the positive unit twist of
the derivative constituent's support by the prescribed support. The
positive derivative order may equal the original rank.

The bound comes from Bernstein and Zelevinsky (1977), §4.7(b), printed
p. 455, `bernstein-zelevinsky-1977-induced-i`,
SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
