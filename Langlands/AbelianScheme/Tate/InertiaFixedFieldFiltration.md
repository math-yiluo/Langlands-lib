# The square-zero filtration on the generic Tate module

Let $N$ be a Néron model over the integers of a nonarchimedean local field $K$ with residue field $F$. Take an algebraically closed separable closure of $K$. Write $W$ for the integers of the inertia fixed field. Assume that the prime $\ell$ is coprime to the residue characteristic, that $\ell$ is a unit in $W$, and that its powers are units on both generic bases. Suppose the geometric special identity component $J$ after base change to $W$ has a split semiabelian presentation. Fix a complex realization of $\mathbb Q_\ell$.

`strictComponentTateEmbedding` sends the rational Tate module of $J$ to the generic rational Tate module by inverse specialization and inclusion of the inertia invariants. The theorem `exists_inertiaFixedFieldFiltration` gives an inertia element $\tau$, a positive exponent $n$, and an operator $U$ on the Tate module of $J$. For every lift of arithmetic Frobenius the following conclusions hold.

* The inertia difference $R=\rho(\tau)-1$ has kernel the image of the embedding and image the embedded toric image. In particular $R^2=0$.
* The $n$-th power of the generic action of the lift restricts to $U$ in these coordinates.
* Over $\mathbb C$, $U$ is semisimple. The $|F|^n$-eigenspace is the toric image, $1$ is absent from the spectrum, and all eigenvalues different from $|F|^n$ have Weil weight one for $|F|^n$.

To obtain one inertia element, choose a difference whose kernel detects all inertia invariants and a second difference whose image is the entire inertia augmentation. The first kernel is contained in the second and the first image is contained in the second. Finite dimensionality and rank-nullity force equality of both dimensions of images, hence of the images themselves. The first difference is square-zero by semistable monodromy.

The component comparison identifies augmentation membership with toric image membership. Since the image of $R$ lies in its kernel, this criterion identifies the entire image of $R$. The residue field model comparison supplies the action on the kernel simultaneously for all arithmetic lifts. The semiabelian weight calculation applies because the image of the unit $\ell$ in the geometric residue field is nonzero. Taking the resulting positive power preserves the filtration.
