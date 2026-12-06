# A maximal subfield stable under a unitary involution

## The record

`UnitaryMaximalSubfield τ` packages a field `P`, finite-dimensional over `E`,
with an `F`-linear involution `σ` that restricts to the quadratic conjugation on
`E`, and an `E`-algebra map `φ : P → B` with `φ (σ x) = τ (φ x)`. The degree
condition is

  `dim_E B = [P : E]²`.

The ambient `B` in the record is only a ring with compatible `F`- and
`E`-algebra structures. In that generality the degree condition does not make
the image of `P` maximal: for `F = ℚ`, `E = ℚ(i)`,
`P = E(√2, √3)` and `B = P(√5, √7)` with complex conjugation, the inclusion
`P → B` satisfies all the fields of the record while `P(√5)` is a strictly
larger subfield. When `B` is a finite-dimensional central simple `E`-algebra,
`φ` is injective because `B` is nonzero, and the centralizer of the image of `P`
has dimension `dim_E B / [P : E] = [P : E]` over `E`, so the image is its own
centralizer and is a maximal subfield.

## Existence

`nonempty_unitaryMaximalSubfield` assumes that `F` is a number field, `E/F` a
separable quadratic extension, `B` a finite-dimensional central simple
`E`-algebra, and `τ` an `F`-linear involution of `B` that restricts to the
quadratic conjugation on `E`. It concludes that a `UnitaryMaximalSubfield τ`
exists; by the previous paragraph its image is a `τ`-stable maximal subfield of
`B`.

The proof applies the unitary norm-torus theorem `numberFieldUnitaryNormTorus`
to the unit element of the quadratic field. At every place of `F`, finite and
archimedean, the identity point of the unitary group has that norm. The theorem
supplies a field of the required degree with a unitary involution and a
compatible embedding at each place. The local-to-global theorem for unitary
embeddings `numberFieldUnitaryEmbedding` gives a single embedding over the
quadratic field that intertwines the involutions.

## Source

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §2, Lemma 2, printed p. 658, chooses an
elliptic maximal torus containing a given rational semisimple element `γ₀` and
uses that it is a maximal torus of the centralizer of `γ₀`. In §1, printed
p. 654, the paper's division algebra `D` has centre the paper's quadratic field
`F`, and its involution induces the nontrivial automorphism of `F` over the
paper's `F₀`. This is the case `B = D` of the theorem above, with the paper's
`F₀` as the base field `F` here and the paper's `F` as the quadratic field `E`
here. The existence result is a derived algebraic input for that choice of
torus: a `τ`-stable maximal subfield gives the maximal torus.

To keep the specified `γ₀` in the division-algebra application, put
`L = E[γ₀]`, a subfield of `D` containing the centre `E`. For a similitude,
`τ(γ₀) = c(γ₀) γ₀⁻¹` with `c(γ₀)` in the base field, so `L` is `τ`-stable.
Since `τ` restricts to the quadratic conjugation on `E`, the fixed field `L^τ`
is a number field over which `L` is a separable quadratic extension. The
centralizer `C_D(L)` is central simple over `L`, is `τ`-stable, and `τ` is
`L^τ`-linear on it. One applies the existence theorem to `C_D(L)` with base
`L^τ` and quadratic field `L`. By the centralizer theorem
`dim_L C_D(L) = dim_E D / [L : E]²`, so a subfield `P` of `C_D(L)` with
`[P : L]² = dim_L C_D(L)` satisfies `[P : E]² = dim_E D`; it is a `τ`-stable
maximal subfield of `D` containing `γ₀`.
