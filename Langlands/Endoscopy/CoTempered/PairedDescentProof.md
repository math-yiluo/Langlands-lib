# Proof of the paired descent on the product Levi

`pairedDescent` proves `PairedDescentStatement` from
`Langlands.Endoscopy.CoTempered.PairedDescent`. It is the specialization in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem 6.5.1, Step 5, pp. 117–118, of the
descent through the two vertical arrows to the product Levi of the paired
extension of Lemma 6.3.1, pp. 106–107.

The proof has two parts. `pairedDescent_of_extensionDescent` derives
`PairedDescentStatement` from `ExtensionDescentStatement`, and
`pairedDescent` applies it to the theorem `extensionDescent` of
`Langlands.Endoscopy.CoTempered.ExtensionDescentProof`.

## The reduction

Fix the data of `PairedDescentStatement`: an occurrence `k` whose full class
`c` has nonzero total weight, a model `M`, a standard module `S` with the
reflection identity, injectivity of the normalized operator
`(M.op c).normalized`, coordinates `A : PairedModels e M c S q₀` and the
reordering data.

* **The reflection clause.** The second clause of `Formulas` at `k`, applied
  to `M`, `S` and the reflection identity, gives
  `M.ActsBy c (TensorProduct.map (D.gl y).extension.toLinearMap LinearMap.id)`.
  Write $T=a\otimes 1$ with $a$ the GL extension. The second part of
  `ActsBy` says that the extension `M.atMaximal c` acts by $T$ pointwise on
  arbitrary sections of the translated maximal induction. Its third part says
  that `M.paired c` acts by $T$ after the normalized operator.

* **Naturality.** `ExtensionDescentStatement` is applied with $q$ the
  standard projection `S.q`, $q_0$ the residual projection, $A$ the
  Whittaker-normalized operator `S.T.op` and $a$ the GL extension
  `(D.gl y).extension`. The GL descent relation $a\,q=q\,A$ is the field
  `S.chart` of `Standard`. The quotient models are built from `A`: the
  slices and the two value equivalences are those of `A`. The two quotient
  formulas follow from `A.left` and `A.right`, since `A.eval` and
  `A.translatedEval` identify the values of the coordinate sections with
  `A.value` and `A.translatedValue` applied to the original values. The
  formula at $P_1$ is `A.atOne`. For the maximal formula, the value at $z$
  of `e.atMaximal f` is, by `A.eval` and `A.extension`, the value at $z$ of
  `M.atMaximal c (A.target f)`. By the reflection clause this is $T$ applied
  to the value of `A.target f` at $z$, which by `A.translatedEval` is $T$
  applied to `A.translatedValue` of the value of `f` at $z$. The remaining
  hypotheses (closed Levi, convergence, regular continuation and the
  reordering models) are passed unchanged. The conclusion is `e.Natural`.

* **Injectivity of the maximal arrow.** If `F.maximal f₁ = F.maximal f₂`,
  then `A.normalized` gives equal values of `(M.op c).normalized` on
  `A.source f₁` and `A.source f₂`. Injectivity of the normalized operator and
  of the equivalence `A.source` gives `f₁ = f₂`.

* **The paired composite.** By definition `e.paired f` is
  `e.atMaximal (F.maximal f)`. By `A.extension` and `A.normalized`,
  `A.source (e.paired f)` equals
  `M.atMaximal c ((M.op c).normalized (A.source f))`. The second and third
  parts of the reflection clause show that this section and
  `M.paired c (A.source f)` both take the value $T$ of the normalized
  section at every point. Smooth induced sections are functions in a
  subtype, so the two sections are equal.

The weight hypothesis and the reflection identity are used only to obtain
the reflection clause of `Formulas`.

## The theorem

`pairedDescent` is `pairedDescent_of_extensionDescent extensionDescent`,
with `extensionDescent` instantiated at the universes of the group and the
fibre, of the reordering space, and of the coefficient spaces of the
application: the standard module, the GL and residual models (all in the
universe of the representation spaces) and the residual slice space.
