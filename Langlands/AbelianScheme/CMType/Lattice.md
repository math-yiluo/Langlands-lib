# The lattice of a CM type

For a CM type $\Phi$ on $L$, let $d=|\Phi|$. The equivalence `index` numbers the
selected embeddings $\sigma_i$ by `Fin d`. The lattice `lattice` is the image
of the diagonal ring map
$$
  \mathcal O_L \longrightarrow \mathbf C^d,\qquad x\longmapsto (\sigma_i x)_i.
$$
The following direct construction supplies the form required by
`ComplexRiemannForm`.

## Discreteness and rank

The type contains one embedding from each conjugate pair. Thus a bound of one
on the sup norm bounds every conjugate of the algebraic integer by one. Only
finitely many such integers exist in $L$, so zero is isolated in the image.
The map is injective since $d>0$. The integral rank of the image is therefore
$[L:\mathbf Q]=2d$. For a discrete subgroup this rank equals the dimension of
its real span, hence the span is all of $\mathbf C^d$.

## The Riemann form

Choose an integral basis of the lattice and let $C$ be the sum of its vector
norms. Round down the coefficients of the constant vector $(C+1)\mathrm i$
in the associated real basis. The error has norm at most $C$, so the resulting
lattice point comes from an integer $a$ with $\Im(\sigma_i a)>0$ for every $i$.

Set $w_i=4\Im(\sigma_i a)$. The real bilinear form `area` is
$$
  E(z,u)=\sum_i w_i(\Re z_i\Im u_i-\Im z_i\Re u_i).
$$
For diagonal images of $x,y\in\mathcal O_L$, grouping the embeddings into
conjugate pairs identifies this sum with
$\operatorname{Tr}_{L/\mathbf Q}((a-\bar a)x\bar y)$. This trace is a rational
algebraic integer and hence an integer. Restricting the range on the lattice
therefore gives the integral bilinear form. Each determinant is alternating
and invariant under simultaneous multiplication by $\mathrm i$. Finally
$E(z,\mathrm i z)=\sum_i w_i|z_i|^2$ is positive for $z\ne0$. Together these
properties prove `riemann`.
