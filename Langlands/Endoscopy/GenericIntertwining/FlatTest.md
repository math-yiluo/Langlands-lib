# Flat families of tests for the outer cell

This is a compact-model lemma for the Jacquet continuation in AGIKMS §1.8
and the induction in stages in §2.3. It concerns only sections. The
inducing representations can vary on a fixed vector space.

Let $S$ be a refinement of $Q=LU$ with smaller parabolic $P$. Suppose
$G=PK$. `Refinement.InnerModel` describes a subgroup $H$ of $L$ contained
in $K$ with $L=(P\cap L)H$. Compactness of these subgroups is unnecessary
for this lemma. Suppose $f_t$ is a flat family of direct sections, meaning
that its restriction to $K$ is independent of $t$.

* `Parabolic.eq_of_eval` uses covariance and the given decomposition to
  determine a section from its restriction to the subgroup.
* `Flat.eval_zero` propagates a zero at any $g=pk$ along the family.
  Covariance by $p^{-1}$ gives a zero at $k$ at parameter zero. Flatness
  preserves this zero, and covariance by $p$ returns to $g$.
* `Refinement.flat_slice` shows that for $x\in K$ the inner section
  $\operatorname{slice}_x(f_t)$ is flat on $H$. Indeed its value at $l\in H$
  is the value at $lx\in K$ times the inverse outer half modulus of $l$.

Now let $Y$ be a subgroup and $1\in W\subset Y\cap K$. Suppose
$\operatorname{slice}_{xy}(f_0)$ is constant on $W$ and zero on $Y\setminus W$.
`Refinement.flat_outerTest` proves
$$
  \operatorname{slice}_{xy}(f_t)=\mathbf 1_W(y)\operatorname{slice}_x(f_t).
$$
On $W$ both slices agree on $H$ by flatness and hence agree everywhere in
$L$. Off $W$ the zero slice at parameter zero gives a zero at every $lxy$
after canceling the invertible half modulus. Each of these zeros persists,
which proves the assertion even when $xy$ lies outside $K$.
