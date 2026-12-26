# Arthur's constants `c^G_M(Y)` do not depend on the regular point `ν`

The theorem `arthurConstantIndependence` proves
`Langlands.Stabilization.Local.Archimedean.ArthurConstantIndependenceStatement`. That statement
is defined in `ArthurCoefficient.lean`, and the Markdown page of that file explains it. Let
`D : RealLeviDatum L H E` be Levi data in a finite-dimensional complex Lie algebra with split
Cartan subalgebra `𝔥`. Let `ν, ν'` be linear forms on `A = 𝔞_M ⊗ ℂ` at which every `θ_P`,
`P ∈ 𝓟(M)`, is nonzero. Then
$$c^G_M(Y)(\nu)=\sum_{P\in\mathcal P(M)}\langle\mu_{P,d}(Y),\nu\rangle\,\theta_P(\nu)^{-1}$$
takes the same value at `ν` and at `ν'`, for every `Y ∈ U(𝔤)`. This is the assertion
"L'expression ci-dessus ne dépend pas de `ν`" of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.1.6, printed p. 993 (identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`). Arthur, *The local behaviour of
weighted orbital integrals*, Duke Math. J. 56 (1988), §12, pp. 282–284, (12.5) (identifier
`arthur-1988-local-behaviour-weighted-orbital-integrals`), treats the special case of
$A_M(F)$-invariant elements $X_i$ and imaginary parameters $\nu$. He identifies $C_i(x)$
with the derivative $D_{X_i}v_M(x)$ of the weight and sets $x=1$.

The proof here uses Arthur's general smooth extension result for $(G,M)$-families
(p. 229 of the same paper). For arbitrary $Y$ we show that the functions
$\Lambda\mapsto\langle\mu_{P,d}(Y),i\Lambda\rangle$ form such a family. Its sum $c_M$
therefore extends smoothly across the walls. Homogeneity of degree zero forces the value
at each regular imaginary point to equal the value of the extension at zero. A polynomial
argument gives the same conclusion for all regular complex points.

The final theorem is
```
theorem arthurConstantIndependence : ArthurConstantIndependenceStatement.{v} :=
  arthurConstantIndependence_of_decomposition arthurDecomposition
```
Here `arthurDecomposition` (in `ArthurDecomposition.lean`) proves `ArthurDecompositionStatement`.
Under the hypotheses on the triple $(\mathfrak p_1,\mathfrak a,\mathfrak v)$, each $Y$ admits
a decomposition
$$Y = Y' + Y'' + s,\qquad Y'\in\mathfrak p_1U(\mathfrak g),\quad
Y''\in\mathrm{Sym}(\mathfrak a)U_{\mathfrak v}\mathfrak v,\quad
s\in\mathrm{Sym}(\mathfrak a).$$
The statement asserts uniqueness only for the symmetric component $s$. It quantifies
$Y'$ and $Y''$ existentially in `IsArthurDecomposition`. The proof uses this statement
as `hdec` to identify projections on a common wall.

## Supporting modules

* `ArthurCoefficientChambers.lean`: for each chamber `S`, the triple `(D.P₁ S, D.A, D.V S)`
  satisfies the hypotheses of `ArthurDecompositionStatement` (`RealLeviDatum.isCompl_chamber`).
  So does the analogous triple at a point of a wall (`RealLeviDatum.isCompl_spanOf`).
* `ArthurCoefficientEnveloping.lean`: comparison of Arthur decompositions along two triples
  (`isArthurDecomposition_transfer`).
* `ArthurCoefficientWall.lean`: for chambers `S`, `S'` adjacent along `v` and `ν(ι v) = 0`,
  `⟨μ_{S,d}(Y), ν⟩ = ⟨μ_{S',d}(Y), ν⟩`
  (`RealLeviDatum.homogeneousEvaluation_eq_of_adjacent`).

## The proof in this file

**Evaluations.** `homogeneousEvaluation_mem`: let `𝒮` be a subalgebra of `X → ℂ` that contains
the coordinate functions `p ↦ ν_p(a)` of a family of points `ν_p`. Then `𝒮` contains
`p ↦ ⟨s_n, ν_p⟩` for every `s ∈ Sym(𝔞)` and every `n`. The proof is by induction on `s`. The
degree-`n` part of a product is a finite sum of products, by `Polynomial.coeff_mul`.
`homogeneousEvaluation_smul` gives $\langle s_n, w\nu\rangle=w^n\langle s_n,\nu\rangle$. Two
subalgebras are used: `smoothFun X`, the smooth functions on a real normed space, and `polyFun`,
the polynomial functions `ℂ → ℂ`. `RealLeviDatum.theta_mem` says that `p ↦ θ_P(ν_p)` lies in
every such subalgebra.

**Linear forms on `A`.** `eq_top_of_ι_mem` says that a complex subspace of `A` containing
`ι(𝔞_M)` is all of `A`, by the field `span_eq`. Two consequences follow. `ext_A`: two linear
forms on `A` that agree on `ι(𝔞_M)` are equal. `coord_mem`: it suffices to check the
coordinates `p ↦ ν_p(ι x)`, `x ∈ 𝔞_M`.

**The imaginary points.** For `Λ ∈ 𝔞_M^*` let `h_Λ ∈ 𝔞_M` represent `Λ` for the inner product,
and put `pointOf Λ = ν_Λ := i B(·, ι h_Λ)` on `A`. By the field `B_real`,
`ν_Λ(ι x) = iΛ(x)` (`pointOf_ι`). Hence `ν_{tΛ} = t ν_Λ` (`pointOf_smul`) and
`θ_P(ν_Λ) = Langlands.GMFamily.theta a S Λ` (`theta_pointOf`), the function `θ_P(iΛ)` of the
Library's theory of `(G, M)`-families.

**The `(G, M)`-family.** `family Y S Λ = ⟨μ_{S,d}(Y), ν_Λ⟩`, with `d = D.codim`. `isFamily` proves
`Langlands.GMFamily.IsFamily D.R D.a (D.family Y)`, which has two parts:

* each `family Y S` is smooth, by `homogeneousEvaluation_mem` for `smoothFun`, because the
  coordinates `Λ ↦ iΛ(x)` are continuous linear;
* adjacent chambers give equal values on the common wall, by
  `homogeneousEvaluation_eq_of_adjacent`, because `Λ(v) = 0` gives `ν_Λ(ι v) = 0`.

`arthurConstant_pointOf_eq_cM` says that `c^G_M(Y)(ν_Λ) = Langlands.GMFamily.cM D.R D.a
(D.family Y) Λ`.

**Homogeneity.** `theta_smul` gives `θ_P(tΛ) = t^{|Δ_P|} θ_P(Λ)`. `card_simpleRoots` proves
`|Δ_P| = dim 𝔞_M − dim 𝔞_G = d`, in two steps:

* the simple roots form a basis of `𝔞_M ∩ 𝔞_G^⊥`, by
  `Langlands.GMFamily.simpleRoots_basis`;
* `𝔞_G ⊆ 𝔞_M`, by `centralSpace_le_of_isLeviSpace`.

Each `family Y S` is homogeneous of degree `d` as well. So `cM_family_smul` gives
`c_M(tΛ) = c_M(Λ)` for `t ≠ 0`.

**Constancy at the imaginary points.** `exists_arthurConstant_pointOf` applies
`Langlands.GMFamily.smoothExtension`, which gives a smooth `f` with `f(Λ) = c_M(Λ)` at every
regular `Λ`. If `Λ` is regular, so is `tΛ` for `t ≠ 0`, hence `f(tΛ) = c_M(tΛ) = c_M(Λ)`. Letting
`t → 0` along `𝓝[≠] 0`, continuity of `f` gives `c_M(Λ) = f(0)`. Thus `c^G_M(Y)(ν_Λ)` equals the
constant `C = f(0)` at every regular `Λ`.

**All regular points.** `arthurConstant_eq_of_pointOf` takes a regular `ν` and defines
`Λ₁ = Im ν ∘ ι` and `Λ₂ = −Re ν ∘ ι` (`realPart`). Put `ν_z = ν_{Λ₁} + z ν_{Λ₂}` for `z ∈ ℂ`.
Then:

* `ν_i = ν` (`ext_A`);
* for real `t`, `ν_t = ν_{Λ₁ + tΛ₂}`.

By `homogeneousEvaluation_mem` and `theta_mem` for `polyFun`, there are polynomials `P_S` and
`T_S` with `⟨μ_{S,d}(Y), ν_z⟩ = P_S(z)` and `θ_S(ν_z) = T_S(z)`. Each `T_S` is nonzero because
`T_S(i) = θ_S(ν) ≠ 0`. Let
$$G=\sum_S P_S\prod_{S'\ne S}T_{S'}-C\prod_S T_S .$$
At every real `t` where no `T_S` vanishes, the previous step gives
`∑_S P_S(t)/T_S(t) = C`, so `G(t) = 0` (`sum_mul_prod_erase_eq`). These `t` are all reals except
finitely many roots of `∏_S T_S`, so `G` has infinitely many roots and `G = 0`
(`Polynomial.eq_zero_of_infinite_isRoot`). Evaluating at `z = i` and dividing by
`∏_S T_S(i) ≠ 0` gives `c^G_M(Y)(ν) = C`.

`arthurConstant_eq` applies this to `ν` and to `ν'`.
`arthurConstantIndependence_of_decomposition` restates the result as
`ArthurDecompositionStatement → ArthurConstantIndependenceStatement`.
