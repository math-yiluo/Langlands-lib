# Finite Galois descent for geometric adelic cocycles

`upRing` extends the first tensor factor from a subfield $E$ to the fixed
algebraic closure $\bar F$. Tensoring over a field preserves injectivity.
If a tensor is fixed by $\operatorname{Gal}(\bar F/E)$, expand it in a
base-changed $F$-basis of $\mathbb A_F$. By
`TensorGaloisPoint.repr_coefficientConjugate` each coefficient is fixed,
hence lies in $E$ by the infinite Galois fixed-field theorem. Taking the
sum over the finite support gives `fixed_tensor`. Affine coordinates then
yield the corresponding descent and injectivity for points of an affine
group (`fixed_point`, `up_injective`). Checking the coefficient maps on
pure tensors gives compatibility with conjugation and local projection.

`split_larger` embeds a finite Galois splitting field of the torus into
$\bar F$ and takes the compositum of its image with a prescribed finite
Galois field. The splitting persists by base change.

For a locally constant adelic cocycle $b$, the finite Galois right
invariance lemma supplies a field that makes $b$ constant on the fibers
of restriction. Enlarge it as above to a splitting field $E$. The cocycle
law gives $b(1)=1$, and for $n$ over $E$ gives
$b(\sigma)=b(n\sigma)=n b(\sigma)$. Thus every value descends. Choose a
section of restriction and descend each value there. Constancy on fibers
recovers all values, and injectivity of `up` proves the descended cocycle
law. This gives `finite_level`.

Conversely `inflate_cocycle` extends the coefficients and composes with
restriction to $E$. Local constancy follows from continuity of restriction
to a finite discrete Galois group. `absProj_inflate` identifies the
projection of this inflated cocycle on a local Galois element with the
finite-level `loc` of `AdelicTorusFinite`.
