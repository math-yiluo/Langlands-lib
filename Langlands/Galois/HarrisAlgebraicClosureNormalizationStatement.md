# Arithmetic normalization over the algebraic closure

`Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement` takes the
continuous Galois representation `W` over `PadicAlgCl ℓ`, the algebraic closure of
`ℚ_ℓ` with its `ℓ`-adic topology. Its companion
`HarrisMiddleDegreeNormalizationStatement` takes `W` over a completion `K_λ` together
with a compatible continuous embedding into `PadicAlgCl ℓ`. [Middle-degree normalization](HarrisMiddleDegreeNormalizationStatement.md)

Let `E` be a CM number field in universe `0` with compact adele quotient and let `c` be
a cuspidal class of `GL_{r+1}` over `E` with an attached spectrum `s`
(`HasSpectralSystem.{0, uW} c s`). The inputs are a coefficient number field `K` with
`j : K → ℂ`, an algebraic Hecke character `μ` of `E`, a prime `ℓ` with a ring isomorphism
`ιℓ : ℂ ≅ ℚ̄_ℓ`, a positive integer `a`, and `W : Objects E (PadicAlgCl ℓ)` with
carrier universe `uA`.

For all but finitely many finite places `w` of `E` outside `s.exceptional`, there
must be a polynomial `P ∈ K[X]` with two properties.

1. For every uniformizer `ϖ` of `E_w`, the complex roots of `P.map j`, counted with
   multiplicity, are `q_w^(r/2) μ_w(ϖ) tᵢ`. Here `q_w` is the residue cardinality and
   the `tᵢ` come from `s.eigenvalues w`.
2. `HasEulerPolynomialAt W w` holds for the reverse of `P^a` with coefficients mapped
   by `ιℓ ∘ j`. This gives unramifiedness and specifies the reversed characteristic
   polynomial of geometric Frobenius.

The conclusion is a continuous representation `R` of `Gal(Ē/E)` over `ℚ̄_ℓ`, with
carrier universe `uV`, dimension `a (r + 1)` and
`IsClozelAssociatedAt.{0, 0, uV, uW} c ιℓ.toRingHom R a`. The normalization keeps
`q_w^(r/2)` and removes `μ_w(ϖ)`, giving the Euler polynomial
`ιℓ((∏ᵢ (1 − q_w^(r/2) tᵢ X))^a)` at almost every `w`.

Clozel's equations (5.3), (5.10) and (5.31) give the two factors in the roots. On printed
p. 142 the middle-degree characteristic polynomial is the `a`-th power of the resulting
polynomial, and the correcting character is applied by class field theory. In the
Library's convention, the `ℚ̄_ℓ`-valued avatar of `μ` sends geometric Frobenius at
almost every `w` to `ιℓ(μ_w(ϖ))`. Twisting `W` by its inverse therefore cancels the
Hecke-character factor. The `r + 1` nonzero roots in the hypothesis, counted with
multiplicity, give Euler polynomial degree `a (r + 1)` and hence the dimension. The CM
parity discussion on pp. 143–144 allows a coefficient system of weight one and motivates
using an algebraic Hecke character with its `ℓ`-adic avatar.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145. Equations (5.2)–(5.3) on
  printed p. 131 and (5.10) on p. 136 fix the Satake and Kottwitz normalizations.
  Equations (5.29)–(5.31) on p. 141 and the end of the proof of Théorème 5.3 on
  p. 142 give the polynomial power and twist. Section 5.3, pp. 142–144, gives
  the CM case. Literature ID `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
  [Article](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665. Printed pp. 656–658 specify
  geometric Frobenius and its characteristic polynomial with multiplicity, including the
  regular case. Section 6, p. 664, gives the passage to the degree-wise polynomial.
  Literature ID `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Article](https://link.springer.com/article/10.1007/BF02100620)
