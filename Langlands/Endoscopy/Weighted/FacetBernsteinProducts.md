# Intermediate cosets in a product of level operators

This module extracts two support facts from the integral structure constants of `Langlands.Shimura.LevelHeckeBasis`. They are used to pass from algebra relations to parabolic cells.

At $x$, the coefficient of $[KgK][KhK]$ counts cosets $zK$ in $KgK$ for which $z^{-1}x\in KhK$. The proof writes this set as a filtered finite set of `HeckeCosets` and reads its cardinality using the real basis coordinate. At $x=gh$ it contains $gK$. Consequently if the product is a linear combination of two double cosets then $gh$ belongs to one of them.

If the product is a single double coset with coefficient one, the cardinality at $gh$ is one. Every intermediate $z$ satisfying these membership conditions then satisfies $g^{-1}z\in K$. This is the uniqueness assertion in `product_unique`.
