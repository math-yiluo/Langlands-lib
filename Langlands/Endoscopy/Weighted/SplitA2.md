# A proper Levi pair in split type A₂

This example tests the determinant in [Halleck–Dubé, Definition 16.7 and Lemma 17.18](https://arxiv.org/pdf/2611.26750v1#page=180),
in particular the covolume ratio in (17.3.1) on p. 180 and the calculation on p. 181.
It uses the split $\mathrm{SL}_3$ cocharacter model in the sum-zero plane with the
Euclidean metric induced from $\mathbf R^3$. The simple coroots
$a=(1,-1,0)$ and $b=(0,1,-1)$ form a basis of its integral lattice.

`directionFlats V` assigns $S^\perp\cap V$ to every subspace $S\le V$.
Orthogonal complementation inside $V$ is involutive, proving both injectivity and
`directionFlats_relative`. Only four indices of this family are used here.
The bottom is the diagonal torus, the lines $A=\mathbf R a$ and $B=\mathbf R b$
index the standard maximal proper Levis, and $L$ is the plane. The full flat is zero.

The [center presentation](PairedSplitting.md) takes as relations the integral
cocharacters in the specified direction. `center_eq` proves $Z_A\cap Z_B=Z_L$
by decomposing each integral pair as $(m,0)+(0,n)$ and using annihilator duality
for the sum. `volT_eq` computes the volume of the torus lattice from the Gram
matrix with diagonal entries $2$ and off-diagonal entries $-1$.

`SplitA2.ComputationStatement` asks for strict Levi inclusions, center index one,
$d=e=\sqrt{3}/2$, torus volume $\sqrt{3}$, and both proper quotient volumes
$\sqrt{3/2}$. These last two volumes are defined by orthogonally projecting the
other simple coroot to the flat. The projected vectors are $b+a/2$ and $a+b/2$.
The three nonzero lattices have no torsion correction, and the volume on the
zero space is one. The statement includes the numerical distinction

$$
 d\frac{\operatorname{vol}(T)}{\operatorname{vol}(A)\operatorname{vol}(B)}=1,
 \qquad d\frac{\operatorname{vol}(A)\operatorname{vol}(B)}{\operatorname{vol}(T)}=\frac34.
$$

Only the first value equals the center index. The second uses the order of volumes
printed in (17.3.1). This is a calculation with explicit lattices and flats, independent
of orbital integrals or a choice of local field.
