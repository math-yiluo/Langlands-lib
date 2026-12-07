# The poles of a completed Hecke L-function

The module `Langlands.Global.Factors.HeckeCompletedLFunctionPolesStatement` states Hecke's theorem
on the poles of the completed L-function of a Hecke character, in the form of Tate's thesis. The
statement is the `Prop`-valued definition `Langlands.Global.HeckeCompletedLFunctionPolesStatement`.
This file does not prove it.

## Setting

`K` is a number field, `χ` a Hecke character of `K` (a continuous quasicharacter of the idele class
group, `HeckeCharacter K`), and `Λ : ℂ → ℂ` a function with `χ.IsCompletedLFunction Λ`
(module `Langlands.Global.Factors.HeckeCompletedLFunction`). That predicate says that `Λ` is
meromorphic on `ℂ` and that on a right half-plane the Euler product of the finite local factors
of `χ‖·‖^s` converges to `Λ s` times the product of the denominators of the archimedean local
factors. So `Λ s` is the completed L-function `L(χ‖·‖^s) = ∏_v L_v(χ_v‖·‖_v^s)`, archimedean
factors included, in Tate's normalization (Tate, *Number theoretic background*, §3.1 and §3.5).
Write `‖x‖` for the normalized idele norm `IdeleAbsoluteValue.full K x`.

## Statement

For every `s₀ ∈ ℂ`:

1. If `χ‖·‖^{s₀}` is the trivial character, that is `χ(x) ‖x‖^{s₀} = 1` for every idele `x`, or
   the idele norm, that is `χ(x) ‖x‖^{s₀} = ‖x‖` for every idele `x`, then there is a function
   `c` analytic at `s₀` with `c(s₀) ≠ 0` and `(s - s₀) Λ(s) = c(s)` for all `s` near `s₀` at which
   `Λ` is analytic. So `Λ` has a simple pole at `s₀`.
2. If `χ‖·‖^{s₀}` is neither trivial nor the idele norm, there is a function `c` analytic at `s₀`
   with `Λ(s) = c(s)` for all `s` near `s₀` at which `Λ` is analytic. So `Λ` is holomorphic at
   `s₀`.

The identities are asserted only at points where `Λ` is analytic because the predicate
`IsCompletedLFunction` determines `Λ` only as a meromorphic function: its values at a discrete set
of points are arbitrary (see the page of `HeckeCompletedLFunction`). The comparison of characters
is made on the ideles, where `χ.onIdeles` is the pullback of `χ`.

## Mathematical content

Tate's thesis (Main Theorem 4.4.1) continues the global zeta integral `ζ(f, c)` of each admissible
`f` meromorphically in the quasicharacter `c`. The only possible poles are at `c = 1` and
`c = ‖·‖`, where they are at most simple with residues `-κ f(0)` and `κ f̂(0)`, respectively.
Here `κ ≠ 0` is the volume of the multiplicative fundamental domain. A zero residue makes
the corresponding singularity removable. Tate's §4.5 attaches to the class of `χ` an explicit function
`f`: the characteristic function of `𝔬_p` at the places outside a finite set `S`, and a special
local function of §2.5 at the places in `S`; each local zeta integral is the local L-factor times
an entire nowhere vanishing function. So `ζ(f, χ‖·‖^s)` is `Λ(s)` times an entire nowhere
vanishing function of `s`. Thus the meromorphic germ of `Λ` has a holomorphic representative
wherever `χ‖·‖^s` is neither `1` nor `‖·‖`.
Poles can occur only when `χ` lies in the class of the trivial character. There every local
function is unramified (`char 𝔡_p^{-1}` or `char 𝔬_p`, `e^{-πx²}`, `e^{-2π|z|²}`), so
`f(0) ≠ 0` and `f̂(0) ≠ 0`: the residues are nonzero and the poles are simple. For other classes
`f(0)` or `f̂(0)` can vanish (for `ξ e^{-πξ²}` at an odd real place, or at a ramified place, §2.5),
but no pole occurs there. The local factors and their product are normalized as in Tate,
*Number theoretic background*, §3.1 and §3.5. The two cases of assertion 1 cannot occur together,
since `‖·‖` is not the trivial character.

Equivalently: if `χ` is not of the form `‖·‖^{-s₁}`, then `Λ` agrees at its analytic points with an
entire function (Tate, *Number theoretic background*, (3.5.5)); if `χ = ‖·‖^{-s₁}`, then `Λ(s)` is
`Γ_ℝ(s - s₁)^{r₁} Γ_ℂ(s - s₁)^{r₂} ζ_K(s - s₁)`, the completed Dedekind zeta function of `K` in
Tate's normalization (without the factor `|d_K|^{(s - s₁)/2}`, which does not affect the poles),
where `r₁` and `r₂` are the numbers of real and complex places. It has simple poles at `s = s₁` and
`s = s₁ + 1` and is holomorphic elsewhere. The exponent `s₁` is unique, because the idele norm takes
every positive real value.

The functional equation of the completed L-functions is
`Langlands.Global.HeckeGlobalFunctionalEquationStatement` (module
`Langlands.Global.Factors.HeckeFunctionalEquationStatement`). It gives meromorphy and the
functional equation, not the location and order of the poles, which are the subject of this
statement.

## Sources

- J. T. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press, 1967, pp. 305–347
  (source `tate-1967-thesis`): §4.4, Main Theorem 4.4.1, printed p. 339; §4.5, the explicit
  functions attached to a class of quasicharacters, printed pp. 342–346.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26
  (source `tate-1979-number-theoretic-background`): §3.1 (local factors) and §3.5, (3.5.1),
  (3.5.3) and (3.5.5), printed p. 16 (global L-functions).
