# Derived coefficient changes of the integral Artin–Schreier kernel

Let `E` be a finite extension of `ℚ_ℓ` in `ℚ̄_ℓ` with integers `𝒪_E` and residue
field `𝔽_E`. The character `condensedIntegerCharacter ℓ E k χ` is obtained from
an integer-valued additive character `χ` by the constant section homomorphism.
Under the two coefficient maps its values become the constant sections for
the induced characters into `E` and `𝔽_E`.

`nonempty_iso_ladicRationalization_artinSchreier` identifies the rationalization
of the integral Artin–Schreier sheaf of a function in degree zero with the
`ℚ̄_ℓ` character sheaf in degree zero. The proof uses the regular-module
pushforward comparison for `𝒪_E → E`, which is invertible on the finite
Artin–Schreier cover. The underived scalar change comparison of the character
image then applies. The derived comparison of a single complex for `𝒪_E → E`,
exact extension along `E → ℚ̄_ℓ`, and the `ℚ̄_ℓ` Fourier kernel coefficient
comparison give the resulting isomorphism.

`nonempty_iso_residue_artinSchreier` identifies the derived reduction of the
same single integral complex with the single condensed character sheaf for
the residue character. For `𝒪_E → 𝔽_E`, the pushforward comparison uses the
monomorphism given by multiplication by a uniformizer on the regular module
and exactness of finite pro-étale direct image. The integral character sheaf
is locally free by the Artin–Schreier chart calculation, hence flat. The
single-complex formula for derived extension of scalars on a flat object
reduces the calculation to the underived one.

These comparisons implement the scalar changes of the character image in the
passage between the finite-coefficient and `ℓ`-adic kernels of Katz–Laumon
1985, §2.4, and Laumon 1987, Théorème (1.3.1.2). The residue comparison in
this module takes place in the condensed coefficient category.
