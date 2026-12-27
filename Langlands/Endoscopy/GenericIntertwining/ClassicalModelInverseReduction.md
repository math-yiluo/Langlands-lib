# From the product law to the inverse law

`classicalModelInverse_of_product` derives `ClassicalModelInverseStatement`
from `ClassicalModelProductStatement`. In the product formula of AGIKMS,
Proposition 1.7.2, take the third Levi and parabolic equal to the first and
put \(w'=w^{-1}\). The remaining calculation is \(R_P(1,\pi)=1\).
The reduction uses the same-Levi hypotheses in `ModelInverse`, including
\(R_{D\mid D}(\pi)f=f\) for all sections \(f\).

## The representative of the composite

`modelInverse_of_modelProduct` works with one frame `U` satisfying
`U.read 1 = 1`. The input `h` is `ModelProduct C U L M L D D' D`.
To apply it to the lifts `r`, `s`, `t`, the proof needs the pinning condition
for `t`. The two hypotheses `b.comp a = Signed.identity n` and `t.rep = 1`
reduce this to `ClassicalModelInverse.pinned_one`.

`Pinning.matrix_id` identifies the Tits matrix with the identity.
Conjugation by `1` preserves the Levi and its based data, and
`Signed.act_identity` gives the lattice and torus identities. The identity
has no sign flips, so it belongs to the connected part and the component
matrix is `1`. The empty word represents this element. Comparing lengths
with the empty word forces every reduced word to be empty, so every
required product of simple pinned matrices is `1`.

## The direct scalar

`ClassicalModelInverse.direct_eq_empty` applies to any path whose final
positive system equals its initial one and whose composite fixes the initial
positive roots. A direct inversion would place both \(\beta\) and
\(-\beta\) in the initial system, contradicting `disj₁`.

The two paths indexing the scalar have these properties for different
reasons. First, `Coroot.act_comp` and `Signed.act_identity` give
\(b(a(y))=y\) on the lattice.

* For dual Levi weights, `ClassicalWeight.Realizes.first` and `.last` identify
  both endpoint systems with `positiveWeights L`. For a weight \(\beta\),
  the second transport law evaluated at \(a(y)\), followed by the first
  at \(y\), gives
  \[
    (w_2(w_1\beta))(b(a(y)))=(w_1\beta)(a(y))=\beta(y).
  \]
  Function extensionality gives the identity on weights.
* For reduced relative roots, `ClassicalFold.Realizes.rel₁` and `.rel₃`
  identify both endpoint systems with `labels L`. The step maps are exactly
  `a.act` and `b.act`.

Thus `P.direct` and `R.direct` are empty. Both products in
`Factors.multiplier` evaluate to `1`, giving `B.direct = 1`.

## Evaluating the operators

Evaluate the product identity at a section `f` and a group element `y`.
On one side `normalizedIdentityOn` applies to `t` with scalar `1` and the
assumed diagonal identity. On the other, `D.map (pr.cast π)` preserves
the value of the section by definition because `pr.cast π` uses the identity
linear equivalence. This yields the desired equality in the common vector
space, even though the two section spaces carry different representation
indices.

`classicalModelInverse_of_product` repeats the first cut or flag in the
third position. For the full orthogonal group it also repeats `D` and its
three subgroup equalities. The split and unitary frames read the underlying
matrix, so they read `1` as `1` by definition after resolving the split
family. The two even orthogonal frames extend scalars and conjugate by a
splitting matrix, which also preserves `1`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2, p. 25, and the decomposition before Lemma A.6.1,
p. 151. Source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
