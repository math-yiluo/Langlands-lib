# Double cosets and orbit sums for the trace transform

Arthur, *A stable trace formula III*, §5, pp. 67–68 uses the trace Paley–Wiener theorem to describe the transform at a fixed height on a component of the tempered spectrum. This module gives an algebraic criterion for the image **before** imposing the height. The height restriction is treated by `SourcePaleyWiener.free_image`.

Write $Y=(\mathbb C^\times)^I$ and let the finite group $W$ act on $Y$. `Torus.invariantLaurent` consists of the Laurent polynomials fixed as functions by this action. `Torus.groupSum` sends $p$ to $y\mapsto\sum_{w\in W}p(wy)$, counting repeated terms. `Torus.invariantLaurent_le` shows that a complex subspace containing the group sums of all monomials contains every invariant Laurent polynomial. Indeed, the inverse image under group summation contains the span of the monomials, and on invariant functions summation is just multiplication by $|W|$. This inclusion does not need an assumption that $W$ preserves Laurent polynomials.

For distributions $\varphi_y$ and a set of outside rows, `SourceCosetImage` asks for two facts on compact tests.

* Every compact open double-coset element has invariant Laurent transform on $Y$.
* For each monomial there is a compact test with its group sum as transform, killed by all outside rows.

For `forward`, choose a compact open level of the test. The double-coset elements span the corresponding Hecke corner by `HeckeAlgebra.Corner.span_range_doubleCoset`, so the inverse image of the invariant Laurent subspace contains the whole corner. For `realize`, take the range of the transform restricted to the joint kernel of outside rows and apply `invariantLaurent_le`.

`image` combines these two directions with `sourcePaleyWiener_iff_compact` under the stated virtual character conditions. This transfers the result to the full source rows on tests compact modulo the centre. The two double-coset and lifting hypotheses still require proofs for any specific spectral family.
