# The reduced affine Springer fibre on a geometric disc

`SpringerReductionStatement` is the split geometric case of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.2.1,
p. 40. Take a split pinned group over a finite field in good
characteristic. Let $K$ be an algebraic closure and let $a$ be a
parameter over $K[[t]]$ with regular semisimple generic value.

The forgetful map to the affine Grassmannian is a closed immersion on
affine tests. The affine Springer functor admits an ind-scheme
presentation by projective schemes of finite type. For **every**
presentation by finite type stages, each stage has a bounded neighborhood
in the geometric topology, and the union of the stage reductions is
represented by a reduced scheme locally of finite type over $K$.

Here `IndSchemePresentation.Reduction` specifies the image on all affine
tests, including nonreduced tests. On $K$-points its inclusion is
bijective. The statement concerns the geometric disc used in §3.4 and
does not assert descent of this scheme to the finite ground field.
