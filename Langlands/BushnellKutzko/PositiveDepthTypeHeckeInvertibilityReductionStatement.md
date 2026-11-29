# Hecke invertibility from intertwining dimension and double-coset factorization

`Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityReductionStatement` is the
implication

```lean
PositiveDepthTypeIntertwiningDimensionStatement.{uF, uρ} →
  PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ} →
  PositiveDepthTypeHeckeInvertibilityStatement.{uF, uρ}
```

The universes `uF` and `uρ` are independent and the same in all three statements. For
kind-(a) data `(J, ρ)`, the first premise bounds the dimension of the intertwining space
at every element of `B_β^×`. The second premise supplies a representative `p s₁ ⋯ s_k`
for each intertwining double coset meeting `B_β^×`. Its factors lie in `B_β^×` and intertwine
`ρ`. The element `p` normalizes `J` and the involutions `sᵢ` satisfy the square and prefix
support inclusions. The conclusion gives a coset-finite Hecke kernel that is a two-sided
inverse to `cosetKernel ρ x Θ` under `conv J`, for `x ∈ B_β^×` and `0 ≠ Θ ∈ I_x(ρ)`.

## Relation to the source

BK93 (5.6.6) gives a support-preserving isomorphism from the affine Hecke algebra.
Its proof uses normalizer units (5.6.7)–(5.6.9), the affine generators and their quadratic
relations (5.6.10), support along a reduced word (5.6.11)–(5.6.14), and the dimension bound
(5.6.15). The implication isolates the ingredients of that argument in the coset-kernel
convention of §4.1. The following explains how the two premises recover the unit argument.

For the normalizer `p`, any nonzero intertwiner is a linear isomorphism by irreducibility.
The kernel supported on `J p⁻¹ J` has inverse supported on `J p J`, with inverse linear
operator at `p`. The coset products have support in `J` and their values at `1` are the
identity, as in (5.6.8).

For an involution `s`, choose a nonzero kernel `f` on `J s J`. If `s ∈ J`, Schur's lemma
makes `f` a nonzero multiple of the unit. Otherwise the square support clause puts
`f * f` in `J ∪ J s J`. Schur's lemma and the bound at `s` give
`f * f = a unit + b f` for complex scalars `a` and `b`. To see `a ≠ 0`, use a
`J`-invariant positive definite Hermitian form and define `f^#(g) = f(g⁻¹)†`, with `†`
the adjoint, as in §4.3. This is a nonzero kernel on `J s J`, so the dimension bound makes
it a nonzero scalar multiple of `f`. The value `(f * f^#)(1)` is the sum of
`f(y) f(y)†` over left cosets `yJ`. It is nonzero because the terms are positive
semidefinite and some `f(y)` is nonzero. Thus `f` has the two-sided inverse
`a⁻¹ (f − b unit)`. This recovers invertibility from the support clause with the same
role as the quadratic relation in (5.6.10).

For a prefix `v` followed by `s`, convolve in the order `f_s * f_v`, where `f_v` is supported
on `J v⁻¹ J` and `f_s` on `J s J`. At a nonzero value at `g`, the convolution support and
kernel covariance give `g⁻¹ ∈ J v J s J ∩ I_G(ρ)`. The prefix clause then places `g` in
`J (v s)⁻¹ J`. Inductively the product is a unit, since the factor kernels are units. This
gives a nonzero invertible kernel on `J x⁻¹ J`, using the double-coset equality at
the final prefix. By the dimension bound at `x` and evaluation at `x⁻¹` as in (4.1.1),
`cosetKernel ρ x Θ` is a nonzero scalar multiple of that invertible kernel.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
See §4.1 and (4.1.1), printed pp. 143–144, §4.3, printed pp. 152–153,
(5.3.2)(iii), printed pp. 176–177, and (5.6.6)–(5.6.15), printed pp. 190–193.
PDF page = printed page + 12.
