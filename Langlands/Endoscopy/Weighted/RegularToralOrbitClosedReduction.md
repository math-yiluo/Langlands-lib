# Closed regular toral orbits from three inputs

The theorem `RationalLie.regularToralOrbitClosed_of_inputs` proves
`RationalLie.RegularToralOrbitClosedStatement` under the three hypotheses
listed below. The argument follows the sketch in
[`RegularToralOrbitClosed.md`](RegularToralOrbitClosed.md) and uses no
hypothesis on the characteristic.

* [`RationalLie.AdjointSliceStatement`](AdjointSliceNeighbourhood.md)
* [`RationalLie.RegularToralSemisimpleStatement`](RegularToralSemisimple.md)
* [`RationalLie.RegularToralCommutingFiniteStatement`](RegularToralCommuting.md)

## Linear algebra lemmas

* `comp_aeval_of_comp` shows that if $f\circ a=b\circ f$ for a linear map $f$, then
  $f\circ q(a)=q(b)\circ f$ for every polynomial $q$. The proof is
  induction over sums and monomials, using
  `Module.End.commute_pow_left_of_commute`.
* `isUnit_aeval_of_isNilpotent` shows that if $a$ is nilpotent and $N(0)\neq 0$,
  then $N(a)$ is a unit. The proof writes $N=X\cdot N_1+N(0)$
  (`Polynomial.X_mul_divX_add`), so $N(a)$ is a nonzero scalar plus the
  commuting nilpotent element $aN_1(a)$
  (`IsNilpotent.isUnit_add_right_of_commute`).
* `maxGenEigenspace_sup_range_ad` shows that in a finite-dimensional Lie algebra,
  the generalized $0$-eigenspace of $\operatorname{ad}y$ together with
  the range of $\operatorname{ad}y$ spans the algebra. Fitting's lemma
  (`LinearMap.eventually_isCompl_ker_pow_range_pow`) gives an $n$ with
  $\ker(\operatorname{ad}y)^{n+1}$ and $\operatorname{im}(\operatorname{ad}y)^{n+1}$
  complementary. The kernel lies in the generalized eigenspace and the
  image lies in $\operatorname{im}\operatorname{ad}y$.

## The main proof

Let $O$ be the orbit of $x$ and $\mathfrak g=\mathfrak g(F)$. The Lie
algebra is finite-dimensional. Coordinates for a basis give a continuous
linear injection into $F^n$, so the module topology is Hausdorff.

1. *The polynomial identity holds on all of $O$.* The semisimplicity
   statement gives $N$ with $N(0)\neq 0$ and
   $\operatorname{ad}x\cdot N(\operatorname{ad}x)=0$. For $g\in G(F)$,
   the Lie automorphism `RationalLie.conjugation G g` intertwines
   $\operatorname{ad}x$ and $\operatorname{ad}(g\cdot x)$. By
   `comp_aeval_of_comp` the identity transfers to $g\cdot x$.
2. *The slice.* Fix $y$ in the closure of $O$. Let $V$ be the generalized
   $0$-eigenspace `(ad y).maxGenEigenspace 0`. It contains $y$, and it is
   closed under the bracket because it is the Engel subalgebra
   `LieSubalgebra.engel F y`. Choose a complement of $V$ and the
   projection $P$ onto $V$. Then $A(z)=P\circ\operatorname{ad}z|_V$ is
   linear in $z\in\mathfrak g$, and for $z\in V$ it is the restriction of
   $\operatorname{ad}z$ to $V$. The restriction $A(y)$ is nilpotent
   (`Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap`).
3. *A determinant.* Write $A(z)$ as a matrix in a basis of $V$
   (`LinearMap.toMatrixAlgEquiv`) and put
   $\psi(z)=\det N(A(z))$. It is continuous because $z\mapsto A(z)$ is
   linear on a space with the module topology and $\det\circ N$ is
   polynomial in the entries. By `isUnit_aeval_of_isNilpotent`,
   $\psi(y)\neq 0$, so $U=\{\psi\neq 0\}$ is an open neighbourhood of
   $y$.
4. *Vanishing.* Let $s\in O\cap V\cap U$. Restrict the identity of
   step 1 to $V$ with `comp_aeval_of_comp`. This gives
   $A(s)\,N(A(s))=0$, and $N(A(s))$ is invertible. Hence $A(s)=0$ and
   $s$ commutes with every element of $V$.
5. *Density.* Let $M$ be a neighbourhood of $y$. The slice statement
   applied to $U\cap M$ gives a neighbourhood of $y$, which meets $O$ in
   some point $g\cdot v$ with $v\in V\cap U\cap M$. Then
   $v=g^{-1}\cdot(g\cdot v)\in O$. Hence $y$ lies in the closure of
   $T=O\cap V\cap U$.
6. *Finiteness.* The empty set is finite. If $T$ contains a point $s_0=h\cdot x$, then by step 4
   every $s\in T$ commutes with $s_0$. So $h^{-1}\cdot s$ lies in $O$ and
   commutes with $x$, by `LeviDescentActual.smul_lie_rational`. Hence
   $T$ lies in the image under $h$ of the finite set from the finiteness
   statement. A finite set is closed, so $y\in T\subseteq O$.
