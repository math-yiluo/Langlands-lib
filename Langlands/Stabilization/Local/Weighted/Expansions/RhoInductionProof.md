# Proof of the induction of the orbital logarithmic coefficients

The theorem `rhoInduction` proves `RhoInductionStatement` at arbitrary
universe levels: `u, v` (the tests `A` on the fibre of $\tilde R$), `w` (the
test space `T` of the first part), `z` (the index type of the basis `B`), `s`
(the local field `F`), `u', v'` (the tests `A'` on the fibre of $\tilde M$),
`z'` (the index type of the basis `C`) and `e` (the Euclidean space `E`).

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10 ("Termes $\rho_J$ et induction"), printed pp. 296–299. The section
begins at the foot of p. 296; the lemma is stated on p. 297,

$$
\rho^{\tilde G}_J(\gamma^{\tilde M},a)=
\sum_{\tilde L\in\mathcal L(\tilde R),\,J\in\mathcal J^{\tilde L}_{\tilde R}}
d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)\,
\rho^{\tilde L}_J(\gamma,a)^{\tilde M},
$$

its proof occupies pp. 297–299, and the "Variante" closes p. 299. The
coefficients $\rho_J$ are those of definition II.3.2(5), printed p. 282:
$\rho^{\tilde G}_J(\gamma,a)=\sum_{\alpha\in J}m(\alpha,\gamma)
\operatorname{sgn}(\alpha,\gamma)u_\alpha(a)\gamma$ for an orbital integral
$\gamma$.

## Normalization

- Haar measures are fixed on all groups, as at the start of the proof on
  p. 297. `P = induceAt p q r hr` is the transpose of the constant term
  `r : A'.Q →ₗ[ℂ] A.Q` from tests on $\tilde M$ to tests on $\tilde R$. It is
  the induction $\gamma\mapsto\gamma^{\tilde M}$ from `geometricAt A p` to
  `geometricAt A' q`.
- `B` is a basis of `geometricAt A p` and `C` a basis of `geometricAt A' q`.
  They stand for the orbital integrals $I^{\tilde R}(u\eta,\omega,\cdot)$ and
  $I^{\tilde M}(v_j\eta,\omega,\cdot)$ of p. 297. The coordinates of
  `P (B i)` in `C` are the coefficients $c_j$ of
  $\gamma^{\tilde M}=\sum_j c_j\gamma_j$ on p. 297. Neither basis needs to be
  finite.
- `rhoValue B x` multiplies `B i` by the scalar `x i` and extends linearly.
  With `x i = classSum F S n J (b i) a`, this is the value at the point `a` of
  the representative of II.3.2(5).
- `basisWeight χ (ρ j)` is $m(\alpha,\gamma_j)\operatorname{sgn}(\alpha,\gamma_j)$
  for the basis element `C j`, and `basisWeight ψ (τ i)` is
  $m(\beta,u\eta)\operatorname{sgn}(\beta,u\eta)$ for `B i`. Here $m$ is the
  Euclidean volume of the orbit vectors (the square root of their Gram
  determinant), the sign is the product of the signs of
  $\langle\alpha_i,\rho(\alpha_i,\cdot)\rangle$, and the coroots are
  normalized by $\langle\alpha_i,\check\alpha_i\rangle=1$, as on p. 297.
- The logarithmic factor is
  $u_\alpha(a)=\prod_i\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$, with the
  residue-normalized absolute value. The upper roots are `D.T`, characters of
  the torus `Torus F I`. The lower roots of a Levi `L` are `D.lower L`,
  evaluated at `torusMap D.M a`, the point corresponding to restriction of
  characters `integralPull D.M`.
- The factor is `descentD D.aG D.aR D.aM L`, the coefficient
  $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$ for the same Euclidean
  measures. The sum runs over `L ∈ D.levis` (the Levi spaces with nonzero
  coefficient) and over the lower classes `J' ∈ D.above L J` that map to `J`.
- The second identity treats roots with a common positive denominator `N`.
  It uses `rationalClassSum F N` and holds for `a` near one. It is the scaled
  form behind the "Variante" at the end of p. 299, in which the roots are
  rescaled by a system of functions $B$ and therefore have rational
  coordinates.

## The proof

**Tested coefficients (`rhoValue_paired`).** This proves the first part,
`RhoValueStatement`. Fix a test `f` and let `l = orbitalTest p r f`, the
functional $\gamma\mapsto\gamma(r f)$. Both sides of the asserted equality are
linear in $\gamma$. The left side is `rhoJ` (or `rationalRhoJ`), followed by
`testCoefficient` at `f` and the inclusion into germs. The right side is
$\gamma\mapsto\operatorname{germ}(a\mapsto l(\mathrm{rhoValue}\,B\,(x\,\cdot\,a)\,\gamma))$.
On `B i` the right side equals `l (B i)` times the germ of `x i`, by
`rhoValue_basis`. The left side takes the same value by `rhoEvaluation`, or
by `rationalRhoEvaluation` when `N > 0`. The private lemma `rhoValue_test`
concludes by basis extensionality (`Module.Basis.ext`).

**Constant scalar on a support (`rhoValue_on_support`).** Write `v` in the
basis `C`. If `x j = d` for every `j` in the finite support of `C.repr v`,
then `rhoValue C x v = d • v`.

**Induction along a filter (`rhoValue_induce`).** Let `P` be linear, and
suppose that for every `i` and every `j` in the support of `C.repr (P (B i))`,
eventually along a filter in `a`, the scalar `x a j` equals
$\sum_L\sum_{J'}d_L\,y_{a,L,J'}(i)$. Then, eventually along the same filter,
`rhoValue C (x a) (P γ)` equals $\sum_L\sum_{J'}d_L\,P(\mathrm{rhoValue}\,B\,y_{a,L,J'}\,\gamma)$.
For `γ = B i` this holds on the intersection of finitely many sets of the
filter, one for each `j` in the support (`eventually_all_finset`). Then
`rhoValue_on_support` pulls out the common scalar, and `rhoValue_basis`
together with the linearity of `P` gives the right side. The general `γ`
follows by induction over the span of the basis (`Submodule.span_induction`).
The zero, sum and scalar steps intersect at most two sets of the filter, so
the argument also works for the neighbourhood filter of one.

**The induction identities (`rhoInduction`).** Fix `i` and a `j` in the
support of `C.repr (P (B i))`. By hypothesis this pair satisfies
`OrbitProjection D χ ψ c (ρ j) (τ i)`. This contains the relation II.1.7(11)
between the orbit vectors, used on p. 298, together with the coroot and basis
conditions. For this pair, `classInduction` (which proves
`ClassInductionStatement`) gives the scalar identity of pp. 297–299,

$$
\sum_{\alpha\in J}m(\alpha,\gamma_j)\operatorname{sgn}(\alpha,\gamma_j)u_\alpha(a)
=\sum_{L}\sum_{J'}d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)
\sum_{\beta\in J'}m(\beta,u\eta)\operatorname{sgn}(\beta,u\eta)u_\beta(a).
$$

In Lean the left side is
`classSum F D.T D.n J (basisWeight χ (ρ j)) a` and the inner sum on the right
is `classSum F (D.lower L) D.n J' (basisWeight ψ (τ i)) (torusMap D.M a)`. The
integral form holds at every `a`, and the form with denominator `N` holds
near one. Applying `rhoValue_induce` with the top filter of `Torus F I`
(and `eventually_top`) gives the integral identity at every point. Applying
it with the neighbourhood filter `𝓝 1` gives the identity with denominator
`N`. The theorem never uses `OrbitProjection` for basis elements `C j`
outside the support of `P (B i)`, and the statement does not assume it there.
