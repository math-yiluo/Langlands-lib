# The fixed inducing family and the residual packet: proof

`Langlands.Endoscopy.Tempered.classicalClasses` proves
[`ClassicalClassesStatement`](ClassicalClassesStatement.md) at all fifteen
universe levels `u v w i g r o l e m y d h b x`, with no hypotheses beyond
those of the statement. The statement prepares the sum over fixed Levi
representations in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix D.2, pp. 181–182; the inverse pullback of a Levi
representation is the one pictured before Lemma 6.3.1 on pp. 106–107. The
proof combines three results of the Library:

- `residualClasses`, the proof of
  [`ResidualClassesStatement`](ResidualClassesStatement.md), used with
  splittings whose index types lie in `Type 0`;
- `cycleNormalization`, the proof of
  [`CycleNormalizationStatement`](CycleNormalizationStatement.md);
- `leviFixedClasses`, the proof of
  [`LeviFixedClassesStatement`](LeviFixedClassesStatement.md), used with the
  index type `Fin q` in `Type 0`.

The file also contains the public lemma `sum_fixed_tags`, a finite-sum
identity used for the last clause.

## The residual classes

Write \(H^\circ\) for `residualGroup B x` and \(\pi_b|_{H^\circ}\) for
`residualRep B x b`. Under the hypotheses on the packet (positive degree,
pairing, multiplicity freeness) and the component hypothesis
`ResidualComponent B x s ε`, `residualClasses` gives admissibility of every
\(\pi_b|_{H^\circ}\) and some family \(S\) of splittings. Applied to this
\(S\), it gives a number \(q\), a family \(R\) of pairwise inequivalent
irreducible admissible representations of \(H^\circ\) indexed by `Fin q`, a
surjective tag map from the summand occurrences \((b,k)\) to `Fin q` with
\(S_{b,k}\simeq R_{\mathrm{tag}(b,k)}\), and a label on `Fin q` with
\(\mathrm{label}(\mathrm{tag}(b,k), z) = \mathrm{sign}_b(z)\) for every
connected element \(z\). These are the witnesses of the first part of the
statement. `residualClasses` also gives, for every automorphism \(\eta\) of
\(H^\circ\) acting as conjugation by \(\varepsilon\), an extension of each
\(R_a\) to \(\eta\).

## Transporting the component action

Now fix the Levi data: the chart \(\alpha : M \to \prod_i H_i\) carrying
\(w\) to the factorwise automorphisms \(\theta_i\), the identification
\(\beta : H_r \to H^\circ\) with
\(\beta(\theta_r h) = \varepsilon\,\beta(h)\,\varepsilon^{-1}\), the models
\(\rho_{a,i}\) and the GL cycle hypotheses on the factors \(i \ne r\). Put
\[
\eta = \beta \circ \theta_r \circ \beta^{-1} : H^\circ \to H^\circ .
\]
Evaluating the hypothesis on \(\beta\) at \(\beta^{-1}(h)\) shows that
\(\eta\) is conjugation by \(\varepsilon\) on \(H^\circ\), so every \(R_a\)
extends to \(\eta\). By construction \(\beta\theta_r = \eta\beta\).

For \(i \ne r\) and each \(a\), the hypothesis `IsGLCycle` on
\(\rho_{a,i}\) and its admissibility give, through `cycleNormalization`,
an extension of \(\rho_{a,i}\) to \(\theta_i\). Only the existence of this
extension is used here, not its normalization.

## The fixed classes of the Levi family

These are exactly the hypotheses of `leviFixedClasses` with the residual
family \(R\), the automorphism \(\eta\) and the identification \(\beta\). It
gives a character family realizing the transported tensor products
\(Y_a = (\boxtimes_i \rho_{a,i}) \circ \alpha\), which is the existence
clause. For any family \(L\) with \(L_a \simeq Y_a\) for all \(a\), it gives
pairwise inequivalence of the \(L_a\) and an equivalence
\(e : \mathrm{Fin}\,q \simeq \mathrm{FixedClass}(L, w)\) with
\((e\,a).\mathrm{val} = a\).

Put \(\mathrm{tag}'(b,k) = e(\mathrm{tag}(b,k))\). Surjectivity of
\(\mathrm{tag}'\) follows from surjectivity of \(e\) and of the tag map.
Since \((e\,a).\mathrm{val} = a\), the value of \(\mathrm{tag}'(b,k)\) in
`Fin q` is \(\mathrm{tag}(b,k)\), so the equivalences
\(S_{b,k} \simeq R_{\mathrm{tag}(b,k)}\) and the label formula carry over
unchanged.

## The weighted sum

Let \(z\) be the inverse of the component index and
\(c(a) = z \cdot \#\{(b,k) : \mathrm{tag}'(b,k) = a\}\), written as a sum of
indicator values. `sum_fixed_tags` proves, for any finite index type \(J\),
any tag map into \(J\), any \(z\) and any \(F : J \to \mathbb{C}\),
\[
\sum_{d \in J} \Bigl(z \sum_b \sum_k [\mathrm{tag}(b,k) = d]\Bigr) F(d)
  = z \sum_b \sum_k F(\mathrm{tag}(b,k)).
\]
Its proof distributes the product over the inner sums, moves \(z\) out,
exchanges the sum over \(d\) with the sums over \(b\) and \(k\), and
evaluates \(\sum_d [\mathrm{tag}(b,k) = d]\,F(d) = F(\mathrm{tag}(b,k))\).
Applied with \(J = \mathrm{FixedClass}(L, w)\) and the tag map
\(\mathrm{tag}'\), it gives the last clause of the statement. Every
occurrence \((b,k)\) contributes its own term, so repeated constituents keep
their multiplicity and inequivalent constituents stay distinct.
