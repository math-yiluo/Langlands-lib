# Split dimensions and support of the induced character

`HasCartanSplitDimensionSupport` says that a function on the zero group vanishes
on regular points of every θ-stable Cartan whose split dimension is smaller
than that of the inducing split component.
`inducedCharacter_hasCartanSplitDimensionSupport` proves this for the class
function defined by the induced Cartan character formula.
`inducedCharacter_eq_zero_on_regular_compactCartan` gives the compact-Cartan
case for a nonzero inducing split component.

Suppose a regular element \(g\) of the Cartan is conjugate into the full Levi
by \(x\). The Levi fixes the split component, so transporting its Lie algebra
by \(\operatorname{Ad}(x^{-1})\) places it in the fixed Lie algebra of \(g\).
Regularity identifies that fixed algebra with the Cartan. The map \(1-\theta\)
takes the transported subspace into the split part of the Cartan. This map is
injective there because its kernel lies in the compact eigenspace. The trace
form is negative definite on the compact eigenspace and positive definite on
the transported subspace by adjoint invariance. The resulting dimension bound
excludes all Levi conjugates when the Cartan split dimension is too small, so
the induced character sum is empty.

The compact-Cartan vanishing is used in Wilfried Schmid, *Two Character
Identities for Semisimple Lie Groups*, Lecture Notes in Mathematics 587 (1977),
Lemma (64), p. 216. The split dimension bound gives the corresponding
criterion for any θ-stable Cartan.
