# Positive loops, loops and integral changes of frame

Fix a commutative ring `k` and a group scheme `G` over `Spec k[[t]]`.
In `Langlands.GroupScheme.Loop`, the parameter is the variable of
`PowerSeries`. Test objects are commutative `k`-algebras `A` in the same
universe as `k`. Covariance in algebras gives a presheaf on affine tests.

* `disc k` sends `A` to `A[[t]]`. The algebra structure over `k[[t]]`
  applies the structure map coefficientwise. `punctured k` sends it to
  `LaurentSeries A`, the localization at the powers of `t` by Mathlib's
  `LaurentSeries.of_powerSeries_localization`. Both functors act on maps by
  applying them to coefficients. This allows nilpotents in `A`.
* `restrict k` is the natural map from power series to Laurent series.
  `laurentMap_coe` checks commutation with change of coefficients by splitting
  at exponent zero. For nonnegative exponents the coefficients agree by
  definition, and for negative exponents the ring map preserves zero.
* `positive G` and `loop G` compose these functors with the group scheme's
  `affinePointFunctor`. `inclusion G` restricts group points along `restrict k`.
  `integral G A` takes its image, so the construction requires no assumption
  of separatedness.
* `cosets G` sends `A` to the **set** of cosets `g G(A[[t]])` in `G(A((t)))`,
  using this image. Equality means that `g⁻¹ h` is integral. Naturality of
  restriction sends integral loops to integral loops, so `mapCosets` is well
  defined. Its functor laws follow on representatives. `project G` is the
  natural projection from loops to these classes.

These definitions isolate the quotient in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.1, printed pp. 38–39
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
They use the disc with a chosen parameter over its residue field in the
field case. Ngô also considers a residue field finite over the ground field,
which requires restriction of scalars to form the functor over the latter.
The general ring and group here suffice for forming the functors. Ngô's
identification with the points of the affine Grassmannian uses a finite
field and a smooth group with connected fibres in his reductive setting.

For comparison, Bouthier–Česnavičius, *Torsors on loop groups and the Hitchin
fibration*, Example 2.2.19, p. 26 of the arXiv copy
(`bouthier-cesnavicius-2022-loop-torsors`, SHA-256
`ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`),
compares the ordinary quotient with a Henselian quotient for a smooth
ind-quasi-affine group over the Henselian ring. The present construction
only forms the ordinary quotient. It makes no identification of this presheaf
with its sheafification or with the functor of disc torsors trivialized on
the puncture.
