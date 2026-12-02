# The Picard identity component as an algebraic space over a DVR

`Langlands.AbelianScheme.SemistablePicardZeroAlgebraicSpaceStatement`
concerns a semistable curve \(X\to\operatorname{Spec}V\) over a discrete
valuation ring \(V\). It asserts the existence of an fppf sheaf \(H\)
with a natural commutative group law and an open immersion into
\(\operatorname{Pic}_{X/V}\) that is a group homomorphism on every
test scheme.

The proposition records algebraicity, separatedness through the closed
diagonal, and smoothness and finite type through a smooth quasi-compact
étale surjective scheme atlas. It also requires every scheme representing
the restriction of \(H\) along a field-valued point of the base to be
connected. The intended \(H=\operatorname{Pic}^0_{X/V}\) selects the
classes belonging to the identity component on each field-valued fibre
of a test scheme.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §8.3, Theorem 1
(printed p. 223, PDF p. 230), gives the algebraicity of the Picard sheaf
under cohomological flatness in dimension zero. The curve case of
§8.4, Proposition 2 (printed p. 232, PDF p. 239), gives smoothness. The
discussion after §8.4, Theorem 3 (printed p. 233, PDF p. 240), defines
the fibrewise identity component and describes its openness. Section 9.4,
Theorem 1 (printed p. 259, PDF p. 266), gives separatedness in the
semistable case.

The connectedness assertion uses the fibrewise description after
§8.4, Theorem 3. That page also records that a connected group scheme
locally of finite type over a field is of finite type. Over the spectrum
of a DVR there are two fibres, so their quasi-compactness gives a
quasi-compact identity component. An étale atlas can then be restricted
to finitely many affine opens whose images cover, giving the
quasi-compact scheme atlas used in the proposition.
