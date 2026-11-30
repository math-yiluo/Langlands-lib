# Relative simple-root coefficients from character norms on split rays

Module `Langlands.Global.AdelicRelativeExponentCoefficients`, namespace
`Langlands.Global.StandardParabolicFamily`. The module states
`RelativeExponentCoefficientsOfRaysStatement` and proves it as
`relativeExponentCoefficientsOfRays`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## The statement

Fix a standard parabolic family `fam` of `G` over the number field `F`,
with maximal split torus `T` and set `Δ` of simple relative roots. For a
standard index `J` write `P_J = M_J U_J`, `A_J` for the split component of
`M_J` and `𝔄_J` (`positiveSplitComponent J`) for the positive real points
of `A_J`, viewed in `P_J(𝔸)`. For a complex character parameter `μ` of
`P_J` and `x ∈ P_J(𝔸)` write `x^μ` for `parameterPower`.

`fam.RelativeExponentCoefficientsOfRaysStatement` says the following. Let
the data and hypotheses be:

- standard indices `Q ≤ I`, with a `Fintype` instance on
  `OmittedLeviSimpleRoot I Q`, the simple roots in `I` and not in `Q`;
- a commutative group scheme `T₀` over `F` with a homomorphism
  `j : T₀ → T`;
- a family `r` giving, for each `α ∈ Δ`, a point `r α` of the positive
  real subgroup `intrinsicSubgroup F T₀` of `T₀(𝔸)`, such that
  `log |β(j(r α))| = 0` for every simple root `β ≠ α` and
  `log |α(j(r α))| > 0` (written with `characterLog` of `j ≫ β`);
- a complex character parameter `μ` of `P_Q`;
- *unit norm on the larger split component*: `|b^μ| = 1` whenever
  `a ∈ 𝔄_I` and `b ∈ 𝔄_Q` have the same image in `G(𝔸)`;
- for each `α ∈ I ∖ Q` a point `b_α ∈ 𝔄_Q` whose image in `G(𝔸)` is the
  image of `r α` under `positiveMap` (the composite `T₀ → T → G` on
  positive points);
- *strict norm on the rays*: `|b_α^μ| < 1` for each `α ∈ I ∖ Q`.

Then `fam.HasNegativeRelativeExponentCoefficients I Q μ` holds: there are
real numbers `d_α < 0` for `α ∈ I ∖ Q` such that, after restriction to
`A_Q`, the real part of `μ` (viewed as a real character of `T` by
`chamberEmbedding Q`) equals `∑_{α ∈ I ∖ Q} d_α α`.

The statement involves no Siegel setup and no automorphic form. It is a
statement of linear algebra on the real character space of `T`, read off
from character norms.

## Proof

Write `u` for `chamberEmbedding Q (Re μ)`, a real character of `T`.

1. *Character norms through the torus.* The private lemma
   `norm_parameterPower_eq_exp_torusPairing` shows: if `x ∈ P_J(𝔸)` and
   `t ∈ T(𝔸)` have the same image in `G(𝔸)`, then
   `|x^μ| = exp ⟨u_J, H_T(t)⟩` with `u_J = chamberEmbedding J (Re μ)` and
   `H_T(t)` the logarithm `characterLog` of `t`. Since `P_J → G` is a
   closed immersion, `x` is the image of `t` under `T → M_J → P_J`, and
   the pullback of a real parameter of `P_J` along that map is its
   `chamberEmbedding`.
2. *The restriction of `u` to `A_I` vanishes.* The character lattice of
   the split torus `A_I` is free of finite rank, so it suffices that `u`
   restricted to `A_I` pairs to zero with every real cocharacter `H` of
   `A_I` (`realParameterPairing_left_eq_zero`). Each such `H` is the
   logarithm of a positive point `x` of `A_I` (`exists_characterLog_eq`).
   The image `a ∈ 𝔄_I` of `x` lifts to `b ∈ 𝔄_Q` with the same image in
   `G(𝔸)` (`exists_positiveSplitComponent_lift_with_values`). That image
   is also the image of the torus point `f_I(x)`, where `f_I : A_I → T`
   is the torus map of the split component. Step 1 and the unit-norm
   hypothesis give `⟨u, H_T(f_I(x))⟩ = 0`, which is the pairing of the
   restriction of `u` with `H`.
3. *Root coordinates.* The kernel of restriction to `A_I` is the real span
   of the simple roots in `I` (`ker_restrictReal_splitComponent`), so
   `u = ∑_{β ∈ I} c_β β` for some real `c_β`.
4. *Signs.* For `α ∈ I ∖ Q`, step 1 applied to `b_α` and `t = j(r α)`,
   together with the strict-norm hypothesis, gives `⟨u, H_T(j(r α))⟩ < 0`.
   By the vanishing hypothesis on `r`, only the term `β = α` survives, and
   it equals `c_α · log |α(j(r α))|`. The positivity hypothesis on `r`
   then gives `c_α < 0`.
5. *Restriction to `A_Q`.* Each simple root in `Q` restricts to zero on
   `A_Q` (`selectedRoot_restrict_splitComponent_eq_zero`). Therefore the
   restriction of `u` to `A_Q` is that of `∑_{α ∈ I ∖ Q} c_α α`, and
   `d_α = c_α` is the required family.

## Origin of the statement

The statement is a coordinate step of the square-integrability sign
condition. In the proof of Lemma 6 of Lapid (printed p. 322), an exponent
`μ ∈ E_{P_w}(φ)` of `φ ∈ A²_P` is written, by Mœglin–Waldspurger I.4.11,
as `μ = ∑_{α ∈ Δ^P_{P_w}} c_α α` with `Re c_α < 0`. In this module the
coordinates of the real part come from character norms instead. Norm one
on the split component of the larger parabolic places the real part in
the root span of its Levi. A strict norm bound on one fundamental ray for
each omitted simple root gives the strict signs. The hypotheses on `r`
are the properties of the fundamental rays given by
`exists_siegelFundamentalRays`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, in: *On Certain L-Functions*, Clay Math. Proc. 13,
  Amer. Math. Soc., 2011, pp. 309–331: §6, Lemma 6 and the start of its
  proof, p. 322.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995, I.4.11, pp. 74–77.
