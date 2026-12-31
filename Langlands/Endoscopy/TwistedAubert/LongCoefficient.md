# Testing a pinned twist on an induced representation

Let \(B\) be a block shape for \(\mathrm{GL}_n(F)\). Write \(w\) for the signed
representative `long F B` of the block reversal. For a linear functional
\(\omega\) on the external tensor of the inducing representations,
`GenericIntertwining.BlockModels.longCoefficient` on the normalized induced
representation at parameter zero is
\[
     f(y)=\omega(y(w^{-1})).
\]
This auxiliary coefficient combines evaluation in the section model of
`GenericIntertwining.Models` with the representative used in
`GenericIntertwining.BlockJacquet`. Its purpose is to detect Whittaker
normalization without choosing a normalization of Haar measure.

Let \(\chi\) be the entrywise character on the upper unipotent group associated
with a nontrivial unitary additive character \(\psi\). Suppose that \(\omega\)
is a Levi Whittaker functional taking the value one on \(v\).
`longCoefficient_testVector` constructs a section \(y\) with \(f(y)=1\) and
\(f(I(u)y)\in\{0,\chi(u)\}\) for all upper unipotent \(u\).
Indeed `exists_cellSection` prescribes \(y(w^{-1}r)\) on the radical of the
reversed shape. It is \(v\) on a compact open subgroup in the kernel of
\(\chi\) and zero elsewhere. Write \(u=ar\) with \(a\) in the upper unipotent
of the reversed Levi. Moving \(w^{-1}aw\) through the section and applying
\(\omega\) contributes \(\chi(a)\), which equals \(\chi(u)\) on the support.

`fixes_of_longCoefficient` assumes that the pinned twist preserves \(\psi\)
on the field, that the induced Whittaker space is a line and that an
intertwiner \(S\) for the twist preserves \(f\) for some nonzero Levi
Whittaker functional. It proves that every induced Whittaker functional is
fixed by precomposition with \(S\). First scale a vector to have value one
under \(\omega\). Intertwining and invariance of \(f\) give
\(f(I(u)Sx)=f(I(\theta u)x)\). The section just constructed therefore
supplies the input to `HasWhittakerTest.of_invariant`. The pinned twist
preserves \(\chi\), so precomposition preserves the Whittaker space. The
open kernel of \(\chi\) and the compact open exhaustion of the upper
unipotent group allow `HasWhittakerTest.fixes` to conclude.
