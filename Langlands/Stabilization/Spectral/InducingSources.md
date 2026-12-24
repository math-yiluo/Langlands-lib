# A common compact subgroup and inducing sources

`InducingSourcesStatement` supplies the source parabolics for the construction of the proper terms in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1205. This is a derived geometric and measure-theoretic result about `InductionData` and `InducingParabolic`.

Let $G$ be connected reductive over a number field. Given a smooth relative dimension $d$ of $G$, there are induction data $D$ with `D.d` equal to $d$ satisfying `HasCommonIwasawa`. This means that for every rational parabolic $p:P\to G$ with a rational Levi $l:M\to P$ the same maximal compact subgroup $K$ gives $p(P(\mathbb A))K=G(\mathbb A)$.

For **any** induction data with this property and any such $p,l$ there exists an `InducingParabolic` for $M$ whose composite embedding into $G$ equals $p\circ l$. The hypotheses include affineness of $P$ and $M$ and local finite type for $M$. The inducing object includes the radical, the Levi retraction, a root presentation, an Iwasawa-compatible Levi Haar measure, a chart on the real character parameters and a continuous nonnegative cutoff of mass one. The construction of transports for normalizing elements is separate.
