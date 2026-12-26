# Weights and the affine part of the diagonal action

Ngô, §7.4.9, separates the affine Tate module from the abelian one by
weights. This calculation uses a finite-field model for the affine part
of the diagonal cap operation. Let $R$ be a Weil complex of weights at most
$-2$ and $K_n$ a family of Weil complexes pure of weights $w+n$ on a
separated scheme of finite type over a finite field. The offset $w$ is
common to the family.

For a morphism
$$
f_n:R\otimes K_n\longrightarrow K_{n-1},
$$
the upper weight bound of the source is $w+n-2$ and the lower bound of
the target is $w+n-1$. Applying `tensorWeights` first to the source and
then to the internal Hom shows that degree zero cohomology of this Hom has
no nonzero Frobenius fixed vector. By `weilVanishing` the underlying
geometric morphism is zero. This proves `affine_cap_forget_zero`.

`capWeilStalk` takes the underlying adic complex to the condensed module
model and evaluates ordinary cohomology at a geometric point.
`HasAffineCapComparison` asks for identifications of its degree $-j$
stalks on the tensor source and target with the tensor of the affine kernel
and column $n$, and with column $n-1$, respectively. Under these
identifications the stalk of $f_n$ on a pure tensor must compute the
diagonal cap operation on that column. The comparison includes the map
and both linear equivalences for each column. Their construction in a
geometric application is a separate hypothesis.

The stalk functor preserves zero morphisms. Applying it to the geometric
vanishing and then using induction on the direct sum over columns proves
`HasAffineCapComparison.kills`. The result is `KillsAffineBlock` on the
specified support row, as needed for independence of the homological lift.
