# Comparison of the normalized reflection with the normalized operator of the Tits lift

The module `Langlands.Endoscopy.CoTempered.NormalizerComparison` states
`NormalizerComparisonStatement`. It compares two normalizations of the
intertwining operator of the maximal reflection:

- the operator `R(s) = r(s)^{-1} J_P(w, π_s)` of
  `MaximalReflectionStatement` (module
  `Langlands.Endoscopy.CoTempered.MaximalReflection`), normalized by a scalar
  `r(s)` and multiplied by a further scalar `e(s)`;
- the operator `κ(s) L(w̃) ∘ F_s(D, w̃⁻¹Dw̃)` (`Lift.normalizedOperator`, module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`), built from a
  same-Levi family `F_s` with `F_s(D, w̃⁻¹Dw̃) = r_A(s)^{-1} J_{w̃⁻¹Dw̃|D}(π_s)`.

The conclusion is that `e(s) R(s)` equals the second operator for every `s` in a
punctured neighbourhood of `0`. This is the identification of `e(s) R(s)` with
the normalized operator of the Tits lift that `ReflectionInverseStatement`
(module `Langlands.Endoscopy.CoTempered.ReflectionInverse`) takes as its
hypothesis 4, with `κ₁ = κ`.

## Notation

- `G` is a locally compact nonarchimedean group with a parabolic decomposition
  `D = (P, M, N)` (`Parabolic G`), `K` a subgroup of `G`, and `V` a complex
  vector space.
- `w̃ = titsLift D ls ε hw` is the Tits lift `ls·ε` of the reflection, as in
  `MaximalReflectionStatement`; `hw` says that `ls·ε` normalizes `M`.
  `Q = w̃⁻¹Dw̃` (`w̃.pullback`) is the parabolic decomposition with Levi factor
  `M` and unipotent radical `w̃⁻¹Nw̃`.
- `π_s` (`π : ℂ → Representation ℂ D.M V`) is a family of representations of
  `M`; `w̃π_s` (`(titsLift D ls ε hw).act (π s)`) is `m ↦ π_s(w̃⁻¹mw̃)`.
- `μ` is a measure on `w̃.domain = (w̃Nw̃⁻¹ ∩ N)\N`, and `ν` a measure on
  `WeylQuotient D.N Q.N 1 = (N ∩ w̃⁻¹Nw̃)\w̃⁻¹Nw̃`.
- `r, r_A, e, κ : ℂ → ℂ` are scalar functions, `S, A ⊆ ℂ` sets.
- `R(s) : I_P(π_s) → I_P(w̃π_s)` is a family of intertwining maps and `F_s` a
  same-Levi family for `π_s` (`SameLeviFamily D.M (π s)`).
- `N(s) = κ(s) L(w̃) ∘ F_s(D, Q)` is
  `(titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)`, where
  `L(w̃) f(g) = f(w̃⁻¹g)` is left translation from `I_Q(π_s)` to `I_P(w̃π_s)`.
- `coeff T f g ω s = ω((T_s f_s)(g))` is a scalar coefficient of an operator
  family `T` along a family of sections `f`, at a point `g ∈ G`, for a linear
  form `ω` on `V`; `Flat D K π f` says that the restriction of `f_s` to `K` does
  not depend on `s` (`GenericIntertwining.Flat`, module
  `Langlands.Endoscopy.GenericIntertwining.Jacquet`).

## The statement

Assume:

1. `M` is closed in `G` and every `π_s` is smooth (`IsSmooth`);
2. conjugation by `w̃` (`Lift.Transports.quotient` of `w̃.transports_pullback`)
   carries `ν` to `μ` (`MeasurePreserving`);
3. `R` is `Normalized K w̃ π μ r R S A` (module
   `Langlands.Endoscopy.CoTempered.MaximalReflection`): `S` is a connected open
   set containing `0` and the nonempty open set `A`; on `A`,
   `R(s) = r(s)^{-1} J(s)` with `J(s)` the Weyl integral
   `(J(s) f)(g) = ∫ f(w̃⁻¹ug) dμ(u)`; the coefficients of `R` along flat
   families are meromorphic on `S`; and `R` is `Continued`;
4. for `s ∈ A`, `F_s(D, Q) = r_A(s)^{-1} J'(s)` with `J'(s)` the same-Levi
   integral `(J'(s) f)(g) = ∫ f(vg) dν(v)` (`D.toLevi.Realizes Q (π s) ν J'(s)`,
   `LeviParabolic.Realizes`, module
   `Langlands.Endoscopy.GenericIntertwining.SameLevi`);
5. `e(s) r(s)^{-1} = κ(s) r_A(s)^{-1}` for `s ∈ A`;
6. `e` is analytic on a neighbourhood of every point of `S`;
7. the coefficients of `N` along flat families are meromorphic on `S`;
8. every section of `I_P(π_z)`, for every `z`, is the value at `z` of a flat
   family;
9. (uniform regularity) there is a punctured neighbourhood of `0` at every point
   `s` of which, for every flat family `f`, every `g` and every `ω`, the
   coefficients `coeff R f g ω` and `coeff N f g ω` are analytic at `s`.

Then for every `s` in a punctured neighbourhood of `0` and every section `f` of
`I_P(π_s)`, `e(s) R(s) f = N(s) f`.

## Why the conclusion should hold

On `A`, the Weyl decomposition `J(s) = L(w̃) ∘ J'(s)` of
`WeylDecompositionStatement` (module
`Langlands.Endoscopy.GenericIntertwining.WeylDecompositionStatement`), which
uses hypotheses 1 and 2, gives
`e R = e r^{-1} L(w̃) J' = κ r_A^{-1} L(w̃) J' = κ L(w̃) F(D, Q) = N` by
hypotheses 3–5. Along a flat family the coefficient
`e · coeff R f g ω − coeff N f g ω` is meromorphic on the connected open set `S`
(hypotheses 3, 6 and 7) and vanishes on the open set `A`; by the identity
theorem it vanishes at every point of `S` where it is analytic. By hypothesis 9
this includes every point of a punctured neighbourhood of `0`, and by
hypothesis 8 every section is the value of a flat family, so the two operators
agree there.

## Why uniform regularity is assumed

Meromorphy at each point gives, for each flat family, a punctured neighbourhood
of `0` on which its coefficients are analytic, but this neighbourhood may depend
on the family. The conclusion is an equality of operators at a single `s`, for
all sections at once, so it needs one punctured neighbourhood for all flat
families. Hypothesis 9 provides it.

For the operators of AGIKMS this holds because the poles are controlled
uniformly in the section. Waldspurger, Théorème IV.1.1, shows that the
same-Levi integral `J_{P'|P}(π ⊗ χ)` of a representation `π` of finite length,
defined by convergent integrals on a cone, is rational in the sense of IV.1
(printed pp. 276–277): there is a single nonzero polynomial `b` on the
unramified characters such that `b(χ) J_{P'|P}(π ⊗ χ) f` is polynomial in `χ`
for every `f` in the compact picture. Along the line `χ = |det|^s` the zeros of
`b`, together with the zeros and poles of the normalizing scalars, form a
discrete set that does not depend on the section. Removing it from a small disc
around `0` gives a punctured neighbourhood as in hypothesis 9. This file states
the comparison with hypothesis 9 as an assumption and does not derive it from
rationality.

## Sources

- H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS). §1.7, printed pp. 23–24: the normalized operator
  `R_P(w, π_λ, ψ_λ) = r_P(w, ψ_λ)^{-1} J_P(w, π_λ)`. §A.6, printed p. 151: the
  decomposition `R_{P_1}(w_1, π_λ) = ℓ(w_1, π_λ) ∘ R_{w_1^{-1}P_2|P_1}(π_λ)`,
  following Arthur §2.3, with `ℓ(w_1, π_λ)` a scalar multiple of `L(w̃_1)` and
  `R_{w_1^{-1}P_2|P_1}(π_λ)` a scalar multiple of the same-Levi integral; this is
  the shape of `N(s)`. Proof of Theorem 6.5.1, Steps 3–4, printed pp. 115–117:
  the operator for the reflection `w_u` and the twist `π_GL|·|^s ⊠ π_0`.
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61, 2013. §2.3, Proposition
  2.3.1, printed p. 83: the normalized same-Levi operators.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
  d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333. §IV.1,
  printed pp. 276–278, Théorème IV.1.1: convergence on a cone and rationality of
  `J_{P'|P}`.
