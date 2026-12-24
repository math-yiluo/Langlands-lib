# Compatible Fourier kernels for ordinary endoscopy

Fix a characteristic-zero nonarchimedean local field $F$, an algebraic closure $K$, connected reductive groups $G,S,H$ and an [ordinary endoscopic context](../LieTrace/OrdinaryGeometry.md) over these fields. Here $S$ is the quasi-split inner form and $H$ is the endoscopic group. Choose a unitary additive character and independently prescribe Haar measures on the three groups of rational points.

Assume [`C.CarriesRoots`](OrdinaryRoots.md). For each root index of $H$,
the same index of $S$ must give the image coroot and the root whose
pullback is the given root of $H$.

`OrdinaryExistenceStatement` asks for three [analytic kernels](Analysis.md) with these exact ambient measures satisfying `OrdinaryContext.Compatible`. Thus the identifications of regular Cartans induced by the inner twist from $G$ to $S$ must preserve the restricted forms and match the torus measures. The same conditions hold for each admissible image from $H$ to $S$, including an image with no lift to $G$. The statement specifies the self-dual exponential normalization on every regular centralizer of each group.

## Derivation

J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154, §2.2 pp. 159–160 and §2.5 p. 162 give the kernel conventions, Cartan identifications and compatibility. The construction uses [compatible invariant pairings](OrdinaryPairings.md), including the descent and extension argument of *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.6, pp. 88–89. The [self-dual choice of orbital measures](OrbitMeasures.md) makes matching of pairings imply matching of measures, since a linear isometry preserves the self-dual normalization. [Existence of each kernel](Existence.md) then applies to the chosen measures. The assertion imposes no identity on transfer factors or values of the three kernels.

## Obstruction even when the forms can be chosen

In the [split example for pairings](OrdinaryPairings.md), take
$G=S=\mathrm{GL}_2$ and $H=\mathrm{SL}_2\times\mathbf G_m$ with the two
admissible maps $(s,u)\mapsto\operatorname{diag}(s,u/s)$ and
$(s,u)\mapsto\operatorname{diag}(s^{-1},us)$. The same regular Lie element
$(\operatorname{diag}(1,-1),1)$ has images
$z=\operatorname{diag}(1,0)$ and $z'=\operatorname{diag}(-1,2)$.
The trace pairing gives values $1$ and $5$ on their squares, but here
the kernel may choose **any** invariant nondegenerate symmetric form $D$
on $\mathfrak{gl}_2$.

Conjugation by the permutation matrix interchanges the two diagonal
coordinates, so the restriction of $D$ to the diagonal has matrix
$\left(\begin{smallmatrix}a&b\\b&a\end{smallmatrix}\right)$.
The two `CompatibleAt` conditions and `RegularChart.Induces` force
$$
a=D(z,z)=D(z',z')=5a-4b.
$$
Hence $a=b$ in characteristic zero, and $v=\operatorname{diag}(1,-1)$
pairs trivially with the whole diagonal. Conjugation by
$\operatorname{diag}(2,1)$ fixes $v$ and scales the two off-diagonal
root spaces by $2$ and $1/2$. Invariance forces $v$ to pair trivially
with both of these spaces as well. Thus $v$ lies in the radical of $D$,
contradicting nondegeneracy before any choice of measures can help.
