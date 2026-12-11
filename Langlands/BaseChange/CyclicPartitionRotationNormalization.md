# Rotation traces induced from column-normalized block intertwiners

Let \(\beta\) be a shape of \(s\) and \(N=ers\), with \(e,r>0\).
In the block of rank \(er\beta_j\), take the centered cyclic
Steinberg product with Steinberg rank \(e\beta_j\) and a
determinant-twist intertwiner acting identically on the
column-parahoric invariants. The unramified character has kernel
given by the orders divisible by \(r\). Additive Haar measure
gives the integer ring mass one, and group Haar measures give
the standard maximal compact subgroups mass one.

The theorem `cyclicPartitionRotationNormalization` computes the
twisted trace for the ambient normalized induction with the
induced operator. For a shape \(\alpha\) of \(s\) and \(k\)
coprime to \(e\), use the repeated shape \((r\alpha)^e\) and
rotation exponent \(krs\). The result is the number of binary
tables with margins \(\alpha,\beta\) times
\((-1)^{Nk-ks}\).

The normalized constant term gives a sum indexed by tables
with margins \(r\alpha,r\beta\). The block rotation trace makes
each column contribute zero unless its entries are \(0\) or
\(r\). Dividing the surviving entries by \(r\) gives the binary
tables. The product of block signs reduces to the ambient
sign because \(\beta_j(\beta_j-1)\) is even and the
\(\beta_j\) sum to \(s\).

[Waldspurger, IV.3 and V.11, pp. 864–865 and 877–878](https://doi.org/10.4153/CJM-1991-049-5)
