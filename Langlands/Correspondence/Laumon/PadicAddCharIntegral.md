# Integral additive characters and their residue characters

`Langlands.Henniart.Laumon.exists_integralAddChar` takes a finite field `k`, a prime
`ℓ ≠ char k` and a nontrivial additive character `ψ : k → ℚ̄_ℓ`. It gives a finite
intermediate field `E` of `ℚ̄_ℓ/ℚ_ℓ` and a character `χ : k → 𝒪_E` lifting `ψ`.
The cardinality of `k` is a unit in `𝒪_E`. For some `c ∈ k`, the residue character
satisfies `χ̄(c) − 1 ∈ 𝔽_Eˣ`. The definition `reduceIntegralAddChar` composes `χ`
with the residue homomorphism and lifts the residue field to the universe of the
étale module category.

The finitely many values of `ψ` lie in some `E`. Put `p = char k`. Each value has
`p`th power `1`, hence norm `1`, and so lies in the ring of integers. The equality
`#k = p^n` and the fact that the residue field of `𝒪_E` has characteristic `ℓ`
show that `#k` is a unit by the local ring residue criterion. Choose `c` with
`ψ(c) ≠ 1`. The geometric sum `∑_{i=0}^{p-1} χ(c)^i` vanishes, since its product
with `χ(c) − 1` is zero in the domain `𝒪_E`. If `χ̄(c)` were `1`, reducing the
sum would give `p = 0` in `𝔽_E`. Thus `χ̄(c) − 1` is nonzero and is a unit.

This is the coefficient argument behind passing from the torsion character
kernel of Katz–Laumon 1985, §2.4, to the `ℓ`-adic kernel of Laumon 1987,
Théorème (1.3.1.2). The proof uses the prime-to-`ℓ` order of the character
values and works for any nontrivial additive character of `k`.
