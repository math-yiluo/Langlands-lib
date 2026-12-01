# Jacquet nonvanishing for a non-maximal simple type of kind (a)

The module `Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetProof` proves

```lean
theorem Langlands.BushnellKutzko.positiveDepthNonmaximalTypeJacquet :
    Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetStatement.{uF, uρ, uπ}
```

The statement (module `Langlands.BushnellKutzko.NonmaximalSimpleTypeJacquetStatement`)
says: let `F` be a nonarchimedean local field, `n > 0`, `ψF : AddChar F ℂ`, and `ρ` a smooth
complex representation of a subgroup `J` of `GL_n(F)` such that `(J, ρ)` is exhibited as a
simple type of kind (a) by `IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)`, with period
`e ≥ 2`. Then every smooth complex representation `π` of `GL_n(F)` that contains `ρ` has
nonzero coinvariants `Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)` for some
block shape `B` with `B.parabolic F ≠ ⊤` and some `g ∈ GL_n(F)`. No irreducibility or
admissibility of `π` is assumed, and the universes of the field, of the carrier of `ρ` and of
the carrier of `π` are independent. [Statement](NonmaximalSimpleTypeJacquetStatement.md)

## Proof

The proof term is

```lean
positiveDepthNonmaximalTypeJacquetReduction positiveDepthTypeHeckeInjectivity
```

It combines two theorems of the Library at the same universes `uF uρ uπ`:

1. `positiveDepthTypeHeckeInjectivity : PositiveDepthTypeHeckeInjectivityStatement` (module
   `PositiveDepthTypeHeckeInjectivityProof`). For `x ∈ GL_n(F)` with image in `B_β^×` and
   nonzero `Θ ∈ intertwiningSpace ρ ρ x`, the Hecke operator `typeHeckeMean ρ π x Θ` is
   injective on `Hom_J(ρ, π)` for every smooth `π`. This is a consequence of BK93 (5.6.6).
   That module derives it from the dimension bound of the intertwining spaces and the
   factorization of the intertwining double cosets, which give a convolution inverse of
   every Hecke kernel supported on one double coset.
   [Hecke injectivity](PositiveDepthTypeHeckeInjectivityProof.md)
2. `positiveDepthNonmaximalTypeJacquetReduction :
   PositiveDepthNonmaximalTypeJacquetReductionStatement` (module
   `PositiveDepthNonmaximalTypeJacquetReduction`). This is the implication from item 1 to the
   target statement. A relative splitting basis of the lattice chain gives a nontrivial
   idempotent `ε` of the hereditary order that commutes with `β`, because `e ≥ 2`. Then `J`
   has an Iwahori factorization with respect to the parabolic subgroup of `ε`, and the
   element `ζ = ϖ_F ε + (1 - ε)` of `B_β^×` contracts its unipotent radical. The
   `β`-extension is intertwined by every power `ζ^r`, which gives a nonzero
   `Θ ∈ intertwiningSpace ρ ρ (ζ^r)`, and `ρ` is trivial on `ζ^{r₀} (J ∩ U) ζ^{-r₀}` for some
   `r₀`. `ContainsType π ρ` gives a nonzero `Φ ∈ Hom_J(ρ, π)`. If the coinvariants of `π`
   along the unipotent radical `U` vanished, then for large `r` the operator
   `typeHeckeMean ρ π (ζ^r) Θ` would kill `Φ`, which item 1 excludes. A block shape `B` and an
   element `g` with `B.conjugateUnipotent g` contained in `U` then give the conclusion. This is
   the argument of BK93 (7.3.1)–(7.3.2) and (7.3.6)(i).
   [Reduction](PositiveDepthNonmaximalTypeJacquetReduction.md)

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), literature ID `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed
page + 12): (7.3.2) and the first remark after it, printed p. 223; (7.3.6)(i), printed
p. 225; the principal lemma (7.3.1), printed p. 222, which BK93 prove in §7.4, printed
pp. 231–233, from the Hecke algebra isomorphism (5.6.6), printed p. 190.
