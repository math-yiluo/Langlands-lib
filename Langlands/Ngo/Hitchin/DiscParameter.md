# Modifications from a point on a finite cover of a formal disc

`Langlands.Ngo.Hitchin.DiscParameterStatement` is a derived comparison for the passage from local to global components in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, printed pp. 72–73, used in §5.5, p. 98. It separates the effect on global components of a transition on a punctured disc from the local problem of writing a loop in the required form.

Let $p:Z\to X$ be finite, flat and locally of finite presentation over an algebraically closed field. Both curves are smooth and integral, $X$ is separated and geometrically connected and $Z$ is proper. Choose a coordinate disc $d$ at a point $v$ of a finite `NeutralKernel.Support` on $X$ and a reduced closed point $y$ of $Z$ over $v$. Let $J$ be a smooth affine commutative group scheme representing the restriction of units along $p$.

`Disc.IsParameter` means that the unit associated with a $J$-loop on the pullback of the punctured disc is given by an equation of $y$ on the pullback of the whole disc. The equation must generate the extended point ideal everywhere on that pullback, including the other points over the centre. The first conclusion is that such a loop $u$ exists.

For the second conclusion take any such $u$. Let $B$ be a finite power of $J$ with coordinates $U$ indexed by a basis $b$ of the lattice $N$. Let $j:G\to H$ and $q:B\to H$ be maps of smooth affine commutative group schemes on $X$. The operation `Disc.changeGroup` is the induced homomorphism on loops after pullback to the disc. Suppose a $G$-torsor $P$ has transition $x$ between frames on the complement of $v$ and the disc. For $n\in N$ write $c_n:J\to B$ for the column of $n$ in the chosen basis. Assume that on the punctured disc

$$
j(x)=q(c_n(u))\,a
$$

where $a$ is the restriction of a section of $H$ on the disc. Then the class of $P$ sent along $j$ equals the image under $q$ of the component of $B$ with lattice degree $n$. Here `latticeDegree` uses `modificationDegree` in each factor. The point ideal has ordinary degree $-1$ and the modification convention gives its parameter degree $1$. The formula allows any $q$, in particular a norm into a common model. It makes no assertion of existence of the indicated factorization for an arbitrary $x$ and $n$.
