# The Lie algebra of a linear real reductive group is reductive

The module `Langlands.Representation.RealReductive.LieAlgebraCentralRadical`
proves that the Lie algebra \(\mathfrak g\) = `R.lieAlgebra` of a real reductive
group `R : RealReductiveGroup 𝔸 G` has central radical
(`RealReductiveGroup.hasCentralRadical_lieAlgebra`), and that every
\(X \in \mathfrak g\) is the sum of a central element and an element of the
derived ideal \([\mathfrak g, \mathfrak g]\)
(`RealReductiveGroup.exists_add_mem_center_mem_derived`). This is the
standard argument that a real Lie algebra of matrices closed under conjugate
transpose is reductive, with the positive involution \(\dagger\) of `𝔸` in
place of conjugate transpose. The proof is done first for an abstract Lie
algebra and then applied to \(\mathfrak g\).

## Positive adjoint-invariant forms

`Langlands.Algebra.IsPositiveAdjointForm B θ` says that a bilinear form `B` on
a finite-dimensional real Lie algebra \(L\) is symmetric and positive definite,
that \(\theta : L \to L\) is an involution, and that
\(B([x,y],z) = B(y,[\theta x, z])\) for all \(x, y, z\): the adjoint of
\(\operatorname{ad} x\) for `B` is \(\operatorname{ad}(\theta x)\). For such a
pair:

- `orthogonalIdeal`: the `B`-orthogonal complement \(I^\perp\) of an ideal
  \(I\) is an ideal. If \(m \perp I\), \(n \in I\) and \(x \in L\), then
  \(B(n,[x,m]) = B([\theta x, n], m) = 0\), since \([\theta x, n] \in I\).
- `eq_zero_of_mem_of_mem_orthogonalIdeal`: \(I \cap I^\perp = 0\) by
  positivity, and `exists_add_mem_orthogonalIdeal`: \(L = I + I^\perp\), from
  Mathlib's criterion `LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint`
  for a reflexive form.
- `lie_eq_zero_of_mem_orthogonalIdeal`: \([I, I^\perp] = 0\), because the
  bracket lies in \(I \cap I^\perp\).
- `radical_le_center`: let \(\mathfrak r\) be the radical and
  \(D = [\mathfrak r, \mathfrak r]\). Writing elements of \(\mathfrak r\) as
  \(d + c\) with \(d \in D\), \(c \in D^\perp\), one has \(c \in \mathfrak r\),
  \([d, c'] = [c, d'] = 0\), and \([c, c'] \in D \cap D^\perp = 0\). Hence
  \([d + c, d' + c'] = [d, d'] \in [D, D]\), so \([D, D] = D\). Every term of
  the derived series of \(\mathfrak r\) after the first is therefore \(D\);
  solvability of \(\mathfrak r\) gives \(D = 0\). Finally, for
  \(x \in \mathfrak r\) and \(w = a + b\) with \(a \in \mathfrak r\),
  \(b \in \mathfrak r^\perp\), one has \([a, x] \in D = 0\) and
  \([b, x] = 0\), so \(x\) is central.
- `hasCentralRadical`: the radical equals the centre (Mathlib's
  `LieAlgebra.HasCentralRadical`), using Mathlib's `center_le_radical` for the
  other inclusion.
- `exists_add_mem_center_mem_derived`: with \(I = [L, L]\), write
  \(x = a + b\), \(a \in I\), \(b \in I^\perp\). For every \(w\),
  \([w, b] \in I \cap I^\perp = 0\), so \(b\) is central.

## The Lie algebra of a real reductive group

`RealReductiveGroup.lieAlgebraDaggerTraceForm` is the symmetrized trace form
`involutionTraceForm R.dagger` of the positive involution \(\dagger\) of `𝔸`,
restricted to \(\mathfrak g\):
\(B(X, Y)\) is the value of `involutionTraceForm R.dagger` on \(X, Y\)
(`lieAlgebraDaggerTraceForm_apply`).
`isPositiveAdjointForm_lieAlgebraDaggerTraceForm` shows that this form,
with \(\theta = \) `R.daggerLie` (\(X \mapsto X^\dagger\) on \(\mathfrak g\)),
satisfies the hypotheses above:

- positivity is `involutionTraceForm_self_pos` for the positive involution
  `R.dagger`, and symmetry is `involutionTraceForm_comm`;
- invariance: \([X, Y] = XY - YX\) in `𝔸`, and the identities
  `involutionTraceForm_mul_left` and `involutionTraceForm_mul_right` move left
  and right multiplication by \(X\) across the form as left and right
  multiplication by \(X^\dagger\), giving
  \(B(XY - YX, Z) = B(Y, X^\dagger Z - Z X^\dagger)\);
- \(\dagger\) is an involution.

The two main results then follow from the abstract statements.
