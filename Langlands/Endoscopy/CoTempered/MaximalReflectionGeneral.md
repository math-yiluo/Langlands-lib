# The maximal reflection at the unitary parameter, for an arbitrary normalizer

The module `Langlands.Endoscopy.CoTempered.MaximalReflectionGeneral` states
`MaximalReflectionGeneralStatement`. It is the statement
`MaximalReflectionStatement` of `Langlands.Endoscopy.CoTempered.MaximalReflection`
with one change: the scalar normalizer of the Weyl integral is an arbitrary
function `r : ℂ → ℂ` instead of the normalizer of a classical maximal step. The
data, the definitions (`titsLift`, `IsLine`, `IsInner`, `imaginaryAxis`,
`pairing`, `coeff`, `Continued`, `Normalized`), the other hypotheses and the
conclusions are those of `MaximalReflectionStatement`. They are described on
the page of `Langlands.Endoscopy.CoTempered.MaximalReflection`.

## Why an arbitrary normalizer

In `MaximalReflectionStatement` the normalizer is
`(x.step 1 one_ne_zero).normalizer` for a datum
`x : GenericIntertwining.ClassicalMaximal`. The two graded factors of a
`ClassicalMaximal` datum are `GenericIntertwining.GradedFactor`s, whose
L-data are `GenericIntertwining.RegularL`. A `RegularL` requires
`L.denominator 1 ≠ 0`, that is, the L-factor is finite at `s = 1`.

AGIKMS's normalizer `λ(w_u) γ_A(0, ψ_{M,s}, ρ^∨_{w_u^{-1}P|P}, ψ_F)^{-1}`
(AGIKMS §1.7, printed pp. 23–24) is built from the L-factors of the
L-parameter attached to `ψ_{M,s}`, which carries the half-integral shifts of
the `SL_2` factors. For a non-tempered Arthur parameter these shifts can be
negative, and a graded L-factor can then have a pole at `s = 1`. For example,
a constituent `|·|^{-1}` contributes `L(s, |·|^{-1}) = (1 - q^{1-s})^{-1}`.
Such graded factors are not `RegularL`, and `MaximalReflectionStatement` does
not apply to them. In
`MaximalReflectionGeneralStatement` the normalizer is any function `r`, and one
may take for `r(s)` AGIKMS's normalizer in any form in which it is available.

The normalizer enters only through `Normalized`: on a nonempty open set `A`,
`R(s) = r(s)^{-1} J(s)` with `J(s)` the Weyl integral for the Tits
representative. The conclusions concern `R` itself and do not mention `r`.

## The statement

`MaximalReflectionGeneralStatement` concerns a locally compact nonarchimedean
group `G` with a parabolic decomposition `D`. It takes a compact open subgroup
`K` with `G = P K`, a Haar measure `ν`, the Tits lift `titsLift D ls ε hw`, the
line `π` with exponent `a`, the form `b`, a measure `μ` on the domain of the
Weyl integral, the normalizer `r`, a scalar function `e`, sets `S` and `A`, and
operator families `R(s) : I_P(π_s) → I_P(w π_s)` and
`R'(s) : I_P(w π_s) → I_P(π_s)`. Assume:

1. `K` is compact and open, `G = P K`, `ν` is a Haar measure, `π` is the line
   of `a`, and `a` is continuous and additive;
2. the induced representations `I_P(π_0)` and `I_P(w π_0)` are admissible;
3. `b` is a Hermitian inner product;
4. every section of `I_P(π_z)`, and of `I_P(w π_z)`, at any `z` is the value
   at `z` of a flat family;
5. `R` is `Normalized` with normalizer `r`, and `R'` is `Continued`;
6. `e` is analytic at `0` and `e(0) ≠ 0`;
7. (a) on a punctured neighborhood of `0`, `R'(s)` and `e(s) R(s)` are inverse
   to each other;
8. (b) on the punctured imaginary axis near `0`,
   `⟨e(s) R(s) f, g⟩ = ⟨f, R'(s) g⟩` for all `f` and `g`.

Then:

- for every flat family `f_s` and every linear functional `l` on functions
  `K → V`, `s ↦ l((R(s) f_s)|_K)` is analytic at `0`; likewise for `R'` along
  flat families of the target;
- `R(0)` is bijective, and `e(0) R(0)` and `R'(0)` are inverse to each other;
- `e(0) R(0)` preserves the pairing.

Taking `r(s) = (x.step 1 one_ne_zero).normalizer s` gives exactly
`MaximalReflectionStatement`.

## Sources

The intended application and the inputs (a) and (b) are those of
`MaximalReflectionStatement`:

- H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS). §1.7, printed pp. 23–24: the normalizing factor
  `r_P(w, ψ_λ) = λ(w) γ_A(0, ψ_λ, ρ^∨_{w^{-1}P'|P}, ψ_F)^{-1}` and the
  normalized operator `R_P(w, π_λ, ψ_λ) = r_P(w, ψ_λ)^{-1} J_P(w, π_λ)`. §6.5,
  proof of Theorem 6.5.1, Steps 3 and 4, printed pp. 115–117.
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61, 2013. Proposition 2.3.1,
  printed p. 83, with Lemma 2.3.4 and (2.3.25)–(2.3.27), printed pp. 90–95.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5. Proposition 3.3.1, printed p. 54.

## What remains external

As for `MaximalReflectionStatement`, the statement is conditional on (a) and
(b) for the Tits lifting used here, on the meromorphic continuation in the
forms `Normalized` and `Continued`, and on the identification of Arthur's
normalization with `e(s) R(s)`. It does not prove that AGIKMS's normalizer
satisfies `Normalized` for a given parameter.

## Why the conclusion should hold

The argument sketched on the page of `MaximalReflectionStatement` uses the
inverse law (a), the adjoint relation (b), admissibility, flatness and the
continuation of `R` and `R'`. It never uses the normalizer, so it applies to
any `r`.
