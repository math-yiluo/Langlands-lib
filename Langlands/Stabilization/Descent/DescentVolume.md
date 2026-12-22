# The determinant of the real map in the auxiliary sum

`DescentVolumeStatement` gives the two factors of the determinant in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.10, printed pp. 723–724, (7)–(10). It uses the orthogonal quotient measures
and takes the local factor on the orthogonal sum of the local spaces.

In the notation of `DescentAlignment`, let $Z=R\cap L$ and assume
$A,R\subseteq M$, $A\cap Z=G$, $A+Z=M$, and $R+L=E$. The global subspaces
$G,A$ carry the metrics of their diagonal images. Write
$X=A\cap G^\perp$, $B=M\cap R^\perp$ and $C=L^\perp$. The map $D$ from $X$
to $B\oplus C$ is the pair of orthogonal projections `descentPair`. Its
transpose sends $(b,c)$ to $\operatorname{pr}_X(b+c)$, by the defining
inner product identity of an orthogonal projection.

`descentPairVolume` is the Gram volume of the union of the two ordered
orthonormal bases of $B$ and $C$ projected into $X$, with their labels kept
disjoint. For an isomorphism this equals $|\det D|$, since a square matrix
and its transpose have the same determinant. Only this case is used.

The statement asserts nonvanishing and the formula

$$d(D)=\mathrm{dDescent}(A,G,M,Z)\,\mathrm{dDescent}(R,Z,E,L).$$

Here `GMFamily.dDescent` gives the Euclidean factor used by
`Local.Weighted.descentD`. The second determinant is taken on the combined
local space. Splitting it into the product over places in (10) and identifying
the spaces by elliptic endoscopy are separate steps.
