# Central Jordan labels from the two normalized bases

Arthur uses the formal Jordan decomposition of *A stable trace formula I*,
§1, (1.3), p. 19, in the proof of *A stable trace formula III*, Lemma 2.1,
pp. 16–18. When the semisimple part is central, the centralizer is the
whole group. The unipotent basis distribution is translated by a central
element. `DistributionBasis.CentralNormalization.jordan` constructs the
two label maps of `CentralJordan` under this normalization and proves
their injectivity in the pair of parameters.

## The action on semisimple parts

For \(z\) rational central and bounded outside \(S\), `translateSS` takes
the image of an ordinary semisimple class under multiplication by \(z\).
`translate_mem_semisimpleClasses` gives the semisimplicity, height and
character conditions. Multiplication by the same central element preserves
geometric conjugacy across components by `Centre.geometricallyConjugate_mul`.
Consequently `translatePart` on stable parts can be evaluated using any
class in the part. Applying this to one such class gives the identity
and product laws.

There is only one unipotent part when one exists. Suppose \(z\) fixes it.
Choose an identity class in the part. Its translate is again an identity
class, so the image of \(z\) on its component lies in the image of the
central torus. `UnipotentLocalization.mem_torusKernel_of_eq` carries this
condition to every component. Applying the result to \(z^{-1}t\) proves
`eq_of_translatePart_eq` for the classes of \(z,t\) in
\(Z(G)_{S,o}Z_S/Z_S\). This argument uses no finite place.

## The labels

`CentralNormalization` requires the functional \(f\mapsto L(f_z)\)
to occur in the corresponding basis on the translated part, for each
unipotent basis vector \(L\). It specifies this separately for the
invariant and extended endoscopic bases, with the representative used
by `classTranslate`. It is an assumption about the choice of bases.

`ordinaryLabel` and `extendedLabel` choose the indicated vectors and
leave the labels outside the unipotent sets unchanged. If two translated
labels agree, their parts agree, hence their central classes agree.
Evaluation on the inverse translate of an arbitrary test now gives
equality of the original functionals. The injectivity of the respective
unipotent bases yields equality of the original labels. This establishes
both injectivity laws on the full test space. It makes no independence
assertion on admissible unstable tests at archimedean levels.
