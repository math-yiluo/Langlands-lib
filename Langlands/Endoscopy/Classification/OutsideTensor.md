# Detection on the complementary product

In the late comparison, the distinguished finite place can be accompanied by real places and additional finite places. In particular, the construction in Arthur, *The Endoscopic Classification of Representations*, Proposition 7.2.1(ii), allows an exceptional character at a finite place. Arthur, pp. 423–424, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, pp. 240–241, motivate separating the real factors. `OutsideTensorStatement` is a derived criterion to combine the tests on these parts of the complement.

For a [local group](OutsideFinite.md), `DetectsLevel U D` means that the distribution $D$ is nonzero on a normalized indicator of some compact open subgroup contained in both $U$ and the identity subgroup. Any nonzero scalar multiple of an unsigned sum of characters of a finite family of smooth admissible representations has this property for every $U$, provided one representation is nonzero.

`OutsideCoordinates` embeds the complementary group $Y$ measurably and multiplicatively into a product of finitely many local groups and a remaining group $Z$. The pushforward measure is the product of the restricted Haar measures and the given measure on $Z$. Assume the local Haar measures and the measure on $Z$ are sigma-finite. The two [test spaces](OutsideRoot.md) on $Y$ and $Z$ specify roots and tests, with mixed convolutions of roots spanning a subspace of the tests.

* `Admits` requires that tensoring any remaining root with normalized indicators at allowed levels gives a root on $Y$.
* `Factors` requires the value on a tensor in the product span on $Y$ to equal the product of the local values and the remaining value, for local identity tests and a remaining test in the product span on $Z$.

Under these assumptions, detection at allowed levels in every finite factor and nonvanishing on the remaining product span imply nonvanishing on the product span on $Y$. A spherical factor can use a specified level when its value is known there. Identifying the shifted transfer with the factored distribution and supplying the local representations are separate inputs.
