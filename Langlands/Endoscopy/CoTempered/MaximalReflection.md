# Regularity and inverse of the maximal reflection at the unitary parameter

This module states, for a nonarchimedean group, the analytic fact about the
maximal reflection that Step 4 of the proof of Theorem 6.5.1 of AGIKMS uses:
the normalized intertwining operator of the reflection `w_u` on the twisted
induced representation is regular at the unitary point `s = 0`, and its value
there is invertible. The module contains one Prop-valued definition,
`MaximalReflectionStatement`, together with the data it is stated in. It does
not prove the statement.

The statement is a conditional reduction. Its inputs are the multiplicativity
and the adjoint relation of Arthur's normalized operators, Arthur (2013),
Proposition 2.3.1, and Mok (arXiv:1206.0882v5), Proposition 3.3.1. Given these, it asserts
regularity, invertibility and unitarity at `s = 0`. It assumes neither the
regularity nor the invertibility of the operator at `0`.

## Sources

- H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS). §1.7, printed pp. 23–24: the Tits lifting, the
  unnormalized operator `J_P(w, π_λ)`, its normalizing factor
  `r_P(w, ψ_λ) = λ(w) γ_A(0, ψ_λ, ρ^∨_{w^{-1}P'|P}, ψ_F)^{-1}` and
  `R_P(w, π_λ, ψ_λ) = r_P(w, ψ_λ)^{-1} J_P(w, π_λ)`. §6.5, proof of
  Theorem 6.5.1, Steps 3 and 4, printed pp. 115–117: the twist
  `π_{M,s} = π_GL |·|_E^s ⊠ π_0`, and the remark that
  `R_P(w_u, π_M, ψ_M)` is well defined and nonzero by Arthur's and Mok's
  propositions.
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61, 2013. Proposition 2.3.1,
  printed p. 83, with its proof on pp. 83–88; (2.3.18) and (2.3.19), printed
  pp. 89–90; Lemma 2.3.4 and (2.3.25)–(2.3.27), printed pp. 90–95.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5. Proposition 3.3.1, printed p. 54, with
  the sketch of its proof from p. 55.

## Scope of the cited propositions

Arthur's Proposition 2.3.1 and Mok's Proposition 3.3.1 have the same form.
Under the hypothesis that the local and global theorems hold for every smaller
`N`, the normalized operators `R_{P'|P}(π_λ, ψ_λ)` of a unitary `π` in the
packet of `ψ` satisfy

- (a) multiplicativity: `R_{P''|P} = R_{P''|P'} R_{P'|P}` (Arthur (2.3.9),
  Mok (3.3.7));
- (b) the adjoint relation `R_{P'|P}(π_λ, ψ_λ)^* = R_{P|P'}(π_{-λ̄}, ψ_{-λ̄})`
  (Arthur (2.3.10), Mok (3.3.8)).

The hypothesis on smaller `N` is the induction hypothesis of the global
arguments in which the propositions are proved and used. Both sources then add
in one sentence that the operator is unitary, and hence analytic, for purely
imaginary `λ`. For `λ` purely imaginary and nonzero, unitarity follows from (a)
and (b). The passage to analyticity at `λ = 0` needs a further argument, since
(a) and (b) are identities of meromorphic families and say nothing at a pole.
This statement isolates that argument (see "Why the conclusion should hold").

Arthur combines these operators with Weyl elements in (2.3.25):
`R_P(w, π, ψ) = ℓ(w, π, ψ) R_{w^{-1}P|P}(π, ψ)` with
`ℓ(w, π, ψ) = λ(w)^{-1} ε_P(w, ψ) ℓ(w̃, π)`, which is multiplicative in `w`
by Lemma 2.3.4. By (2.3.26)–(2.3.27) this operator is
`r_P(w, ψ_λ)^{-1} J_P(w̃, π_λ)`, with normalizing factor `λ(w)` times
`L(0) ε(0)^{-1} L(1)^{-1}` for `π_{ψ,λ}` and `ρ^∨_{w^{-1}P|P}`. This is the
AGIKMS factor `λ(w) γ_A(0, ψ_λ, ρ^∨, ψ_F)^{-1}`, with
`γ_A(s) = ε(s) L(1+s) / L(s)`, once the `L`- and `ε`-factors of `π_{ψ,λ}` are
identified with those of the parameter. The statement allows any scalar `e(s)`,
analytic at `0` with `e(0) ≠ 0`, by which the normalization of the inputs
differs from that of AGIKMS. Under the identification of the factors, `e = 1`.

## Data

All names below are in `Langlands.Endoscopy.CoTempered.MaximalReflection`,
except those from `Langlands.Endoscopy.GenericIntertwining` and `IsAdmissible`.

- `titsLift D ls ε hw` is the lift (`GenericIntertwining.Lift D D`) with
  representative `ls · ε`. Following AGIKMS §1.7, `ls` is the
  Langlands–Shelstad representative of `w_T`, and `ε = 1`, except for
  `G = O_{2n}(F)` and `det w = -1`. There `ls` is the representative of
  `w_T ε^{-1}` and `ε` is the chosen element of `O_{2n}(F) \ SO_{2n}(F)`.
  This is the full even orthogonal convention. `hw` says that the
  representative normalizes the Levi subgroup `D.M`.
- `IsLine π a` says `π_s(m) = e^{s a(m)} π_0(m)`. For the twist of §6.5,
  `a(m) = log |det m_GL|_E` on `M = GL_k(E) × G_0`. The statement assumes that
  `a` is continuous and additive.
- The target family is `(titsLift D ls ε hw).act (π s)`, the representation
  `m ↦ π_s(w̃^{-1} m w̃)` (`Lift.act`). It plays the role of `w_u π_{M,s}`.
- `IsInner b` says that `b` is a Hermitian form, conjugate-linear in its first
  argument, with `b(v, v) > 0` for `v ≠ 0`. `pairing K ν b σ f f'` is
  `∫_K b(f(k), f'(k)) dν(k)`. When `b` is `π_0`-invariant and `s` is purely
  imaginary, this is the invariant inner product of the compact picture of the
  induced representation, for which Arthur's adjoint is taken.
- `coeff T f g ω s = ω((T_s f_s)(g))` is a scalar coefficient of an operator
  family along a family of sections.
- `Continued K T`: along every flat family (`GenericIntertwining.Flat`, the
  restriction to `K` independent of `s`), each coefficient is meromorphic at
  `0`, and if it has a limit `c` on the punctured neighborhood then its value at
  `0` is `c`. This is the convention that the operator at `0` is the value of
  the meromorphic continuation wherever that value exists.
- `Normalized K w π μ r R S A` says that `R` is the normalized Weyl operator.
  On a nonempty open set `A`, `R_s = r(s)^{-1} J_s`, where `J_s` is given by the
  Weyl integral `(J_s f)(g) = ∫ f(w̃^{-1} u g) dμ(u)` over
  `w.domain = (w̃ N w̃^{-1} ∩ N)\N` (`Lift.Realizes`). The coefficients along
  flat families are meromorphic on a connected open set `S` containing `A` and
  `0`, and `R` is `Continued`. By the identity theorem the coefficients on `S`
  are then those of the meromorphic continuation of `r^{-1} J`, outside a
  discrete set. For the actual operator one takes for `A` a half-plane
  `Re s > c₀` of absolute convergence on which the normalizer is finite and
  nonzero, and `S = ℂ`.
- The normalizer is `r(s)`, the `normalizer` of the step `x.step 1` of a
  `GenericIntertwining.ClassicalMaximal` datum `x`. By the theorem
  `ClassicalMaximal.normalizer` it equals
  `(λ(w)/λ₀) γ_A^{tensor}(s)^{-1} γ_A^{second}(2s)^{-1}`. With the graded
  factors of `ρ^∨_{w_u^{-1}P|P}` attached to `ψ_{M,s}`, this is AGIKMS's
  `λ(w_u) γ_A(0, ψ_{M,s}, ρ^∨_{w_u^{-1}P|P}, ψ_F)^{-1}`; the page of
  `ClassicalMaximal` describes the two grades and the constants.

## The statement

`MaximalReflectionStatement` concerns a locally compact nonarchimedean group
`G` with a parabolic decomposition `D`. It takes a compact open subgroup `K`
with `G = P K` and a Haar measure `ν`. It takes the Tits lift, the line `π`,
the form `b`, the measure `μ` on `w.domain`, the classical maximal datum `x`, a
scalar function `e`, sets `S` and `A`, and operator families
`R(s) : I_P(π_s) → I_P(w π_s)` and `R'(s) : I_P(w π_s) → I_P(π_s)`. Assume:

1. the induced representations `I_P(π_0)` and `I_P(w π_0)` are admissible;
2. every section of `I_P(π_z)`, and of `I_P(w π_z)`, at any `z` is the value
   at `z` of a flat family;
3. `R` is `Normalized` with normalizer `r(s)`, and `R'` is `Continued`;
4. `e` is analytic at `0` and `e(0) ≠ 0`;
5. (a) on a punctured neighborhood of `0`, `R'(s)` and `e(s) R(s)` are inverse
   to each other;
6. (b) on the punctured imaginary axis near `0`,
   `⟨e(s) R(s) f, g⟩ = ⟨f, R'(s) g⟩` for all `f` and `g`.

Then:

- for every flat family `f_s` and every linear functional `l` on functions
  `K → V`, `s ↦ l((R(s) f_s)|_K)` is analytic at `0`; likewise for `R'` along
  flat families of the target;
- `R(0)` is bijective, and `e(0) R(0)` and `R'(0)` are inverse to each other;
- `e(0) R(0)` preserves the pairing.

In the intended application `R(s)` is AGIKMS's `R_P(w_u, π_{M,s}, ψ_{M,s})`,
and `e(s) R(s)` is Arthur's (or Mok's) operator `R_P(w_u, π_{M,s}, ψ_{M,s})`.
`R'(s)` is their operator for `w_u^{-1}` on the Weyl-translated induction,
followed by the identification of its target with `I_P(π_{M,s})`.
Hypothesis (a) is then the multiplicativity of Lemma 2.3.4 and (2.3.9). (b)
is the adjoint relation (2.3.10), resp. (3.3.8), at `-λ̄ = λ`. The
admissibility and the flat families hold because `π_GL ⊠ π_0` is admissible,
parabolic induction preserves admissibility, and restriction to `K`
identifies the induced spaces for all `s`, as the twist is trivial on
`P ∩ K`.

## What remains external

The statement is conditional on the following, which it does not prove:

- (a) and (b) for the Tits lifting `w̃` used here, including the even
  orthogonal case with `ε`. Arthur and Mok state them for the quasi-split
  groups of their books, under the induction hypothesis on `N`;
- the meromorphic continuation of the operator, in the form `Normalized`, and
  of the reverse operator, in the form `Continued`;
- the identification of Arthur's normalization with AGIKMS's up to `e`.

## Why the conclusion should hold

This explains the intended proof, which the module does not contain. Fix a
flat family `f_s`. An open subgroup of `K` fixes `f_s` for all `s`, hence
fixes `R(s) f_s`. By admissibility and flatness, the restrictions
`(R(s) f_s)|_K` lie in one finite-dimensional space `W` of functions on `K`.
On `W` every linear functional is a combination of coefficients
`F ↦ ω(F(k))`, so `s ↦ (R(s) f_s)|_K` is meromorphic at `0`. On `W` the
pairing is a norm, because `G = P K` and a nonzero function in `W` is nonzero
on an open subset of `K`. On the punctured imaginary axis (a) and (b) make
`e(s) R(s)` an isometry, so the coefficients stay bounded along the axis and
have no pole at `0`. The value convention identifies their limit with the
value at `0`. The same argument applies to `R'`, and passing to the limit in
(a) and (b) gives the inverse and the unitarity at `0`.

## Related results in the Library

For general linear groups over a `p`-adic field, the theorem
`Langlands.NormalizedIntertwining.unitaryIsomorphism` proves the analogous
regularity and unitarity of the normalized operators at unitary parameters,
from an adjoint relation and an inverse relation. Its formulation is specific
to the general linear models and does not apply to the classical groups here.
