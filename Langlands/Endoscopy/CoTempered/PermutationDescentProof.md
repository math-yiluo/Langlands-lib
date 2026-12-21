# Descent to the normalized GL permutation operators

`Langlands.Endoscopy.CoTempered.permutationDescent` proves
[`PermutationDescentStatement`](PermutationDescent.md). Given an analytic
realization `X : D.PermutationRealization A hc`, the proof uses `A` itself
as the merged GL induction. For each block-preserving permutation $\sigma$
it takes the linear map of `(X.op σ).selfMap`, the normalized map followed
by the induced extension. The key point is that the operator on the original
induction acts by this map on the GL factor and by the identity on the
residual representation.

## Reading the operator in the product Levi

Fix a [staged view](StageDescent.md) `Y`, an inner line `Λ` realizing an
operator $a$, and first factor data `Φ` for $b$. The lemma
`StageView.InnerLine.FirstFactor.view_op` proves

$$
\mathrm{view}(af)(x)=(b\otimes\mathrm{id})\,\mathrm{view}(f)(x).
$$

Two normalized operator identities enter the proof.

1. Apply `GenericIntertwining.NormalizedStepStatement` to `Λ.line` with the
   same refinement at source and target. The ambient operator satisfies
   $R(0)=\mathrm{induce}(J(0))$. By `Λ.op`, transporting $af$ by `Y.bridge`
   therefore gives the induced $J(0)$ applied to the transported section,
   followed by the induced inner extension `Y.insideExtension Λ.e Λ.κ.hom`.
2. Apply `GenericIntertwining.ProductLevi.FirstNormalizedStatement` to
   `Φ.line` with the inner measure, scalar and region of `Λ`. Under the two
   product identifications $E_0$ and $E'_0$ from `Φ.product 0` and
   `Φ.product' 0`, this gives
   $$
   J(0) E_0(t)=E'_0\bigl((J_1(0)\otimes\mathrm{id})t\bigr).
   $$

`StageView.view_bridge` expresses the staged view as the product view after
`bridge`. The proof applies
[`ProductLevi.view_induce`](../GenericIntertwining/ProductLevi.md) first to
the extension using `Φ.compatible`, then to $J(0)$ using the second identity.
`StageView.view_start_first` uses `Φ.initial` to convert from the original
product coordinates to those of $E_0$. The resulting operator on the view is

$$
(\mathrm{extension}\otimes\mathrm{id})
\circ(J_1(0)\otimes\mathrm{id})
\circ(\mathrm{start}^{-1}\otimes\mathrm{id}).
$$

`TensorProduct.map_comp` combines the three maps. The pointwise equality
`Φ.factor` gives $b=\mathrm{extension}\circ J_1(0)\circ\mathrm{start}^{-1}$
by `LinearMap.ext`, proving the claim.

## Reading the residual representation

Here the second induction is from the whole group. Write $e$ for its
identification with the representation space by `smoothInducedTopLinearEquiv`.
`StageView.secondTop_apply` expresses `secondTop` pointwise as the view
followed by $\mathrm{id}\otimes e$. This last map is a linear equivalence
(`e.lTensor`). Thus equality of `secondTop` values implies equality of the
product views at each point. Injectivity of `ProductLevi.view` and of
`bridge` gives `StageView.secondTop_injective`.

Since $\mathrm{id}\otimes e$ commutes with applying $b$ on the first factor,
`TensorProduct.map_comp` turns `view_op` into
`StageView.InnerLine.FirstFactor.secondTop_op`.

## Constructing the permutation data

`permutationDescent_of_steps` builds
[`Q : D.Permutations`](MaximalReduction.md). For each packet occurrence $d$
with label $c$, the view is `(X.inner c).secondTop` using smoothness of
`S.model c`. Its injectivity gives `faithful`, and `secondTop_op` applied to
`X.factor c σ` gives `descend`. The choices `Q.gl := A` and
`Q.R σ := (X.op σ).selfMap.toLinearMap` make the equality of GL inductions
and the transported equality of operators both reflexive.

`permutationDescent` discharges the two hypotheses with
[`GenericIntertwining.normalizedStep`](../GenericIntertwining/NormalizedStepProof.md)
and [`GenericIntertwining.ProductLevi.firstNormalized`](../GenericIntertwining/ProductLeviFirstFactorProof.md).
The theorem retains all ten universe parameters of the statement.

## Scope in the reduction to a maximal parabolic

Kaletha–Mínguez–Shin–White, §2.7, Lemma 2.7.2 (`kmsw-1409-3731`, `chap2.tex`,
`lem:lirdesc2`, lines 522–525 and 746–753), identifies the ambient intertwiner
with an induced operator. Atobe–Gan–Ichino–Kaletha–Mínguez–Shin apply this to
$\mathrm{GL}_{k_1+\cdots+k_t}(E)\times G_0$ in the proof of Lemma 6.2.1
(`agikms-2410-13504-v3`, `2410.13504.tex`, §6.2, lines 7632–7645, p. 104).
The result here gives the descent for the supplied realization. The next step
in that proof, that the GL intertwiner is the identity, is the separate
condition `Presentation.Permutations.Normalized`.
