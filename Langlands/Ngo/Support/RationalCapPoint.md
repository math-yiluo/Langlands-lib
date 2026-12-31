# Computing a cap projection kernel at a rational point

`RationalCapPointStatement` gives a pointwise comparison for the use of
the radical in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§7.1.4 (pp. 111–112) and §§7.7.4–5 (pp. 129–130). The formulation is a
consequence of how pullback and stalk evaluation enter the homological
cap construction of §7.4. It concerns a single fibre.

Let ℓ be prime and K algebraically closed of characteristic distinct
from ℓ. Let S be a K-scheme with Noetherian underlying space and r a
K-point. Write T for Spec K, y for its closed point and x for r(y).
The statement supplies the following facts.

* K is strictly Henselian local. There are isomorphisms of functors
  identifying evaluation at y with field evaluation after identity
  pullback, and the degree −1 stalk at y with `pointDbGrade` in degree
  −1 after derived identity pullback.
* The residue map at y is integral. The resulting `capSections.residueIso`
  from evaluation at x to pullback along r followed by evaluation at y
  preserves tensors and satisfies `CapPointKernel`.

For an evaluation comparison θ, `CapPointKernel` tests every bounded
constructible complex H on S and every map v from its pullback along r
to a bounded constructible complex D on T. Factor r by first taking the
identity of T. The kernel of `traceHomologyProjection` for v is the kernel
of the composite of the degree −1 stalk comparison for θ and the degree
−1 stalk map of v on T. This equality holds for every choice of the
isomorphism to the geometric grading after identity pullback. It allows
the kernel condition on a quotient to be expressed directly on ordinary
stalks. It does not address the use of other strict local rings to compare
different points under specialization.
