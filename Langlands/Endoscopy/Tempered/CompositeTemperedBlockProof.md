# Proof: composite twisted endoscopic character identity for tempered parameters

Module `Langlands.Endoscopy.Tempered.CompositeTemperedBlockProof`. It proves
`compositeTemperedBlock : CompositeTemperedBlockStatement.{u, v, w, i, g, r, o, a, a₀, e, l, b, c, k}`,
the statement of the module `Langlands.Endoscopy.Tempered.CompositeTemperedBlockStatement`
(see its Markdown page for the meaning, the intended instance and the sources). The proof
argues directly and does not use `Langlands.Endoscopy.Tempered.LeviDescentStatement`, of
which the statement is an instance.

## Proof

Write `P = Hecke.TestFunction.pullback α.symm.toHomeomorph`, the linear equivalence from test
functions on `GL_n(E)` to test functions on `Q.glGroup.X`.

Single matching tests. Let `Q.Matches (P f) hp hm`. The Levi transfer hypothesis gives
`ct f = ∑ l, SchwartzBruhat.piTensor (a l)` with `CompositeMatch Q₀ α₀ (a l none) (z l)` and
`Q.value hp hm = ∑ l, z l * ∏ j, Character.distribution (ν (some j)) (ρ (some j)) (hρ (some j)) (a l (some j))`.
By the twisted induction hypothesis, the twisted trace of `f` is the twisted distribution of
`FiniteTensor.external ρ` with `PiTensorProduct.map C` at `ct f`. This distribution is linear,
so it is the sum over `l` of its values at the product tests `piTensor (a l)`. The Library
theorem `Langlands.BaseChange.twistedDistribution_external_piTensor` writes each of these as
`∏ i, twistedDistribution (ν i) (ρ i) (hρ i) (C i) (a l i)`. `Fintype.prod_option` splits this
product into the middle factor and the product over the pairs. The middle-block hypothesis
replaces the middle factor by `z l`. On each pair `C (some j) = 1`, and
`Langlands.BaseChange.twistedDistribution_one` identifies the twisted distribution for the
identity with `Character.distribution`. The sum is therefore the right side of the expression
for `Q.value hp hm`.

Exactness. Let `CompositeMatch Q α f z`: `P f = ∑ k, c k • φ k`, where each `φ k` matches a
finite sum of tensors `hp k`, `hm k` for `Q` and `z = ∑ k, c k * Q.value (hp k) (hm k)`. Applying
`P.symm` gives `f = ∑ k, c k • P.symm (φ k)`, and `P (P.symm (φ k)) = φ k` matches. Linearity of
the twisted distribution and the first part give the twisted trace
`∑ k, c k * Q.value (hp k) (hm k) = z`.

Totality. If `P f` matches `hp`, `hm` for `Q`, then `CompositeMatch Q α f (Q.value hp hm)` holds
with one term, coefficient `1` and test `P f`.
