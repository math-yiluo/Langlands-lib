# Covector-valued points of finite Dieudonné modules

For a finite Dieudonné module $M$ over a perfect field $k$ of prime characteristic $p$, `points` is the additive group of Witt-linear maps from $M$ to full covectors over a test algebra that commute with $F,V$. The map `precompose` is contravariant in $M$. The following detection results are intended for identifying modules by the points of their associated functors.

`exists_pow_kill` gives a uniform $p$-power exponent for any finite length Witt module. The images of multiplication by powers of $p$ stabilize by Artinianity, and the stable image vanishes by Nakayama's lemma. Field-covector dual forms separate elements by `dual_separates`. Indeed `torsionEmbedding` embeds the module into its dual with values in Witt fractions modulo integers. Evaluating the embedding at a second argument and using `perfectFieldCovector` gives the required forms.

`seriesPoint` uses `CartierDual.seriesEval` to turn a field-covector dual form into a point over the fractional Cartier series algebra $C_p(k)$. This construction commutes with restriction along an intertwiner, and only the zero form gives the zero point.

`points_separate` shows that these tests detect elements of $M$. The common kernel of all points over $C_p(k)$ is stable under $F,V$, so it is itself a finite Dieudonné module. Every series point restricts to zero on it, hence every dual form restricts to zero there. Dual separation proves the claim.

For an intertwiner $f:M\to N$, suppose first that precomposition is injective on points over $C_p(k)$. Any form on the cokernel gives a form on $N$ whose series point restricts to zero on $M$. By injectivity that point vanishes, and hence so does the form. Dual separation on the cokernel gives surjectivity of $f$. Conversely, if precomposition is surjective, every point on $M$ vanishes on the kernel of $f$, so $f$ is injective. In particular a bijection on these points detects a bijection of underlying modules.
