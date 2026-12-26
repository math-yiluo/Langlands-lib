# Points near a regular point are conjugate into its Lie centralizer

The module `Langlands.Endoscopy.LieKernel.RegularLocal` proves the local structure of
the regular locus of the Lie algebra $\mathfrak g(F)$ of a connected reductive group $G$
over a nonarchimedean local field $F$ of characteristic zero. The regular points form an
open set. Near a regular point $x$, every point is a rational conjugate of a regular
point of the Lie centralizer $\mathfrak c=\ker\operatorname{ad}x$ (`Cartan G x`) with the
same rational torus, and it has the same discriminant factor as $x$. This is the
$p$-adic form of the submersion argument for the map
$G(F)\times\mathfrak c\to\mathfrak g(F)$, $(g,v)\mapsto\operatorname{Ad}(g)v$, near
$(1,x)$ (Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, Lecture Notes
in Math. 162, 1970).

## Linear algebra

Let $L$ be a Lie algebra over a field $F$, $C\subseteq L$ a subspace and $v\in L$.

* `lieDiscriminant_eq_det C v hC h`: if $\ker\operatorname{ad}v=C$ and
  $\operatorname{ad}v$ preserves $C$, the Lie discriminant of $v$ is the determinant of
  the map induced by $\operatorname{ad}v$ on $L/C$.
* `sup_range_eq_top C v hC h hv`: if $L$ is finite-dimensional, $\ker\operatorname{ad}v=C$
  and the Lie discriminant of $v$ is nonzero, then $C+\operatorname{im}\operatorname{ad}v=L$.
  The induced map on $L/C$ has unit determinant and so is surjective. For $z\in L$ pick
  $w$ with $[v,w]\equiv z\bmod C$; then $z=-([v,w]-z)+[v,w]$.
* `exists_continuous_det C`: for a topological field $F$ and $L$ finite-dimensional with
  its module topology, there is a continuous $\Delta\colon L\to F$ such that $\Delta(v)$
  is the determinant of $\operatorname{ad}v$ on $L/C$ whenever $\operatorname{ad}v$
  preserves $C$. Fix a basis $b$ of $L/C$ and lifts $u_j$ of its vectors, and let
  $\Delta(v)=\det\bigl(b^*_i([v,u_j]\bmod C)\bigr)_{i,j}$. Its entries are linear in $v$,
  hence continuous, and the matrix is that of the induced map in the basis $b$
  (`LinearMap.det_toMatrix`).
* `isClosed_submodule V W`: if in addition $F$ is Hausdorff, every subspace $W$ of a
  subspace $V\subseteq L$ is closed in $V$. In coordinates on $V$
  (`RegularNull.nonempty_coordinates`) every linear form on $V$ is continuous, and $W$ is
  the intersection of the kernels of the forms vanishing on $W$
  (`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`).

## Conjugation

For a group scheme $G$ over $F$ with $\mathfrak g(F)$ = `Space G`:

* `regular_smul g hv`: if $v$ is regular, so is $g\cdot v$ for every $g\in G(F)$. The Lie
  discriminant is conjugation invariant (`LeviDescentActual.lieDiscriminant_smul_rational`).
  The centralizer of $g\cdot v$ is represented by the torus $t$ of $v$ composed with the
  inner automorphism of $g$ (`GeometricLie.centralizer_shift`), which is again a maximal
  torus (`IsMaximalTorus.comp_iso`).
* `sendsTorus_smul g h`: if `torus G v = torus G x`, then $g$ carries the torus of $x$
  to that of $g\cdot v$ (`SendsTorus G x (g • v) g`), since the stabilizer of $g\cdot v$
  is $g\,\mathrm{Stab}(v)\,g^{-1}$.
* `lie_mem_cartan`, `mem_cartan_self`, `ker_ad_eq_cartan`, `cartan_le_comap`: the Lie
  centralizer of $x$ is a subalgebra containing $x$ (Jacobi identity). It is the kernel
  of $\operatorname{ad}x$ and is stable under $\operatorname{ad}v$ for each of its
  points $v$.

## Local statements

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ connected
reductive (`hG : IsConnectedReductive G`).

* `eventually_conj_cartan hG x hx U hU` (any characteristic): if the Lie discriminant of $x$ is nonzero and
  $U$ is a neighbourhood of $x$, then every $y$ near $x$ has the form $y=g\cdot v$ with
  $g\in G(F)$ and $v\in\mathfrak c\cap U$. By `sup_range_eq_top`,
  $\mathfrak c+\operatorname{im}\operatorname{ad}x=\mathfrak g(F)$, and
  `RationalLie.adjointSlice` (the slice theorem, for smooth $G$) gives the conclusion.
* `exists_good_nhds hG x hx`: for regular $x$ there is a neighbourhood $M$ of $x$ such
  that every $v\in\mathfrak c\cap M$ is regular, has `torus G v = torus G x`, and has the
  same discriminant factor as $x$.
* `eventually_regular hG x hx`: for regular $x$, every $y$ near $x$ is regular, has
  `lieDiscriminantFactor F y = lieDiscriminantFactor F x`, and there is $g$ with
  `SendsTorus G x y g`.
* `isOpen_regular hG`: the set of regular points is open.

`exists_good_nhds`. Take the finite family $s$ of subspaces from
`RegularCartan.exists_bad`. Its union is closed in $\mathfrak c$ (`isClosed_submodule`)
and misses $x$, so it is the trace on $\mathfrak c$ of a closed set $Z\not\ni x$. Let
$\Delta$ be the continuous determinant of `exists_continuous_det` for $C=\mathfrak c$.
By `lieDiscriminant_eq_det`, $\Delta(x)$ is the Lie discriminant of $x$, which is
nonzero. The normalized absolute value of $\Delta$ is therefore constant near $x$
(`Unramified.residueNormalizedAbsoluteValue_eventually_eq` and continuity). Let $M$ be
the intersection of the complement of $Z$ with the set where
$|\Delta(v)|=|\Delta(x)|$. For $v\in\mathfrak c\cap M$, `exists_bad` shows that $v$ is
regular with the same torus and with Lie centralizer $\mathfrak c$. Hence its Lie
discriminant is $\Delta(v)$ (`lieDiscriminant_eq_det`), whose absolute value is that of
$\Delta(x)$, and so its discriminant factor $\sqrt{|\cdot|}$ is that of $x$.

`eventually_regular`. By `eventually_conj_cartan` with $U=M$, every $y$ near $x$ is
$g\cdot v$ with $v\in\mathfrak c\cap M$. Then $y$ is regular (`regular_smul`), and its
discriminant factor is that of $v$ by conjugation invariance of the Lie discriminant,
hence that of $x$. Finally, $g$ sends the torus of $x$ to that of $y$
(`sendsTorus_smul`). `isOpen_regular` follows by `isOpen_iff_mem_nhds`.
