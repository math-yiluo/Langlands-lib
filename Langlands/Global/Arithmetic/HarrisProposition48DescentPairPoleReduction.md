# The equality of the twisting exponents from limits of pair logarithmic series

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleReduction`. It proves that
the three propositions of `Langlands.Global.Factors.SpectralPairLogLimitStatement` imply
`Langlands.Global.Harris.Proposition48DescentPairPoleStatement` (module
`HarrisProposition48DescentMultiplicityReduction`), the equality of the `a` twisting exponents in
the descent step of Harris's Proposition 4.8 with multiplicity (Henniart 2001, §5.10).

## Statement

`Proposition48DescentPairPoleReductionStatement.{uF, uV}`:

```
CuspidalSelfPairLogLimitStatement.{0, uV} →
  CyclicBaseChangeTwistSumPairLogLimitStatement.{0, 0, uV, uV} →
  WeakInductionTwistedPairLogLimitStatement.{0, 0} →
  Proposition48DescentPairPoleStatement.{uF, uV}
```

`proposition48DescentPairPoleReduction` proves it. Only the standard axioms are used.

## Source

G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres Bordeaux 13
(2001), §5.10, printed p. 181: from `(*)` the L-function `L(Σ_T ⊗ Σ_T^∨, s)` has a pole of order
`a²`, which is possible only if all `χ_i` are equal. The proof below follows this argument with
the logarithms of partial Euler products in place of the L-functions, and the base change to `D`
in place of the irreducibility of the induced representation on restriction to `D`.

## The proof

Fix the data of the statement, two indices `k`, `l`, and write `p = [D : E]`,
`ζ_v = η_v(ϖ_v)` and `χ_j = ξ · ((ψ η^j) ∘ N_{E'/E})`.

1. *Order of `ζ_v`.* `η^p = 1` (`HeckeCharacter.IsTrivialOnNorm.pow_finrank_eq_one`), so
   `ζ_v^p = 1` at every place, and every power `η^c` has finite order.
2. *The three limits.* The first proposition is applied to `T₀` and `s`, the second to
   `D/E`, `η`, `S₀`, `T₀`, `S`, `ψ` and `s`, and the third to `t k` (weakly induced from
   `χ_{i k}`) and `μ = η^c` for every `c`. One finite set `U` of places of `E` contains the
   finite sets they provide for `c < p`, the exceptional sets of `s` and `t k`, and the finite
   set of places where one of the following fails: `s` and all `t j` are defined, the Euler
   identity `s^a = ∏_j t_j` holds, each `t j` agrees with the Euler polynomial induced from
   `χ_{i j}` for every family of uniformizers above `v` and `E'/E` and `χ_{i j}` are unramified
   above `v`, and `η` is unramified at `v`
   (`HeckeCharacter.cyclicNormKernelUnramifiedOrder`).
3. *One place.* Let `v ∉ U`, `A` the spectrum of `s` and `B_j` that of `t j` at `v`.
   - `mul_sum_map_of_eulerPolynomial_pow`: since the Euler polynomials of the concatenation of
     `a` copies of `A` and of the concatenation of the `B_j` agree, the multisets agree
     (`CuspidalSpectralRigidityReduction.coe_eq_of_eulerPolynomial_eq`), so
     `a · tr(A^M) = ∑_j tr(B_j^M)` and `a · tr(A^(-M)) = ∑_j tr(B_j^(-M))`.
   - `finiteUniformizerValue_normComp_twist`: at the canonical uniformizer of a place `w` above
     `v`, `χ_j(ϖ_w) = χ_{j₀}(ϖ_w) · (ζ_v^d)^(f(w|v))` when `ζ_v^(j₀) ζ_v^d = ζ_v^j`. It uses
     `normComp_finiteComponent` and `normComp_finiteUniformizerValue`, which give
     `η(N ϖ_w) = ζ_v^(f(w|v))`; the factor `ψ(N ϖ_w)` is the same for all `j`.
   - `inducedEulerPolynomial_eq_comp` turns this into an identity of induced Euler polynomials,
     `P_{χ_j}(X) = P_{χ_{j₀}}(c X)`, and `sum_map_of_eulerPolynomial_comp` with
     `Eigenvalues.eulerPolynomial_scale` gives `B_j = c_j · B_k` with `c_j = ζ_v^(i j + p − i k)`.
   - `place_identity` multiplies the two sums. With `twist_exponent`, which reduces exponents
     modulo `p` through `pow_eq_pow_of_natCast_eq`, it gives
     `a² ζ_v^(eM) tr(A^M) tr(A^(-M)) = ∑_{(j₁, j₂)} ζ_v^(c(j₁, j₂, e) M) tr(B_k^M) tr(B_k^(-M))`
     with `c(j₁, j₂, e) = (e + i j₁ + p − i j₂) mod p`.
4. *Series.* Multiplying by `q_v^(-Mσ)/M` and summing over `v ∉ U` and `M ≥ 1`, with the
   summability of the third proposition (`Summable.tsum_finsetSum`), gives for real `σ > 1`
   and every `e`: `a² · normalized s s (η^e) σ = ∑_{(j₁, j₂)} normalized (t k) (t k)
   (η^(c(j₁, j₂, e))) σ`.
5. *Sum over the twists.* Summing over `0 ≤ e < p` and rotating each inner sum
   (`sum_range_mod_add`), the sum over `e` of the twisted series of `t k` equals the sum over
   `e` of the twisted series of `s`. By the second proposition the latter tends to `1`; by the
   third each twisted series of `t k` tends to a natural number `N e`. Hence
   `∑_{e < p} N e = 1`.
6. *No twist.* For `e = 0` the left side is `a²` times the untwisted series of `s`, which tends
   to `a²` by the first proposition, and the right side tends to `∑_{(j₁, j₂)} N((i j₁ − i j₂)
   mod p)`. Hence `a² = ∑_{(j₁, j₂)} N((i j₁ + p − i j₂) mod p)`.
7. *Counting* (`eq_of_sum_pairs`). Each `N e ≤ 1`, and `a²` is the number of pairs, so every
   pair contributes `1`. The diagonal pairs give `N 0 = 1`, so `N e = 0` for `0 < e < p`, and
   every `(i j₁ + p − i j₂) mod p` is `0`. Since `i j₁, i j₂ < p`, this forces `i j₁ = i j₂`;
   in particular `i k = i l`.

The hypotheses on the problem (`IsAuxiliaryValid`, `IsSpaced`, one Mackey class, conjugate
self-duality, the Mackey constituent and stability of `S`, cuspidality data other than the base
change) are not used: the base change `S` of `S₀`, through the second proposition, replaces the
irreducibility of the induced representation on restriction to `D` in Henniart's argument.

## Helper results (namespace `Langlands.Global.Harris.DescentPairPole`)

- `sum_map_finiteSum`: an additive function summed over a concatenation of spectra
  (`Eigenvalues.finiteSum`) is the sum of its sums.
- `powerTrace_eq_sum_map`, `powerTrace_inv_eq_sum_map`: power traces of a spectrum and of its
  inverse as sums over the underlying multiset.
- `finiteComponent_pow`, `finiteUniformizerValue_pow` (from `CuspidalTwistIdentities`), `heckeTwist_pow`: local components and
  uniformizer values of `χ^n` are `n`-th powers.
- the results named in the proof above.

## Sources

- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres Bordeaux
  13 (2001), §5.10, printed p. 181. Registered `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
