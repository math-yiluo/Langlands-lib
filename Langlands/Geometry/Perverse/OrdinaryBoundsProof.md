# Ordinary truncation and the dimension bounds for the middle conditions

`Langlands.Geometry.Perverse.ordinaryBounds` proves
[`OrdinaryBoundsStatement`](OrdinaryBounds.md) for every prime $\ell$ and every
scheme $X$ with noetherian underlying space. The proof uses the
[middle conditions](Basic.md) on `Db ℓ X` directly, without assuming the
existence of a middle t-structure. All truncations below are ordinary truncations in the
ambient derived category of pro-étale modules.

## Staying in the constructible category

Suppose $K$ in `Db ℓ X` has ordinary lower bound $a$ and upper bound $b$. In
`ordinary_truncations`, $\tau^{\le n}K$ has bounds $a,n$ and $\tau^{\ge n}K$
has bounds $n,b$. Each cohomology sheaf of a truncation is either zero or
isomorphic to the corresponding cohomology sheaf of $K$. The proof applies
`DerivedCategory.homologyProperty_truncLE` and
`DerivedCategory.homologyProperty_truncGE` to constructibility, using
`ProEtale.isConstructibleModuleObject_of_isZero` and
`ProEtale.IsConstructibleModuleObject.of_iso`. Thus both truncations belong
to `Db ℓ X`.

## Upper bounds

Suppose `le ℓ X n K` holds. In degree $i>n$ every geometric fibre of
$\mathcal H^i K$ vanishes, since a nonzero fibre would force $i\le n$.
In `ordinary_of_le`, `ordinary_constructible` lets us apply
[`isZero_iff_fibers`](GeometricDetectionProof.md) to this sheaf. It is zero,
so $K\in D^{\le n}$.

For the comparison in the other direction, assume $\dim X\le d$ for a natural
number $d$ and $K\in D^{\le n-d}$. A nonzero fibre at $x$ in degree $i$ forces
$i\le n-d$, since evaluation preserves zero objects. Hence $i\le n$, and
`topologicalKrullDim_subspace_le` gives
$$
 \dim\overline{\{x\}}\le \dim X\le d\le n-i.
$$
This proves both tests in `le_of_ordinary`, including the bound on the natural
number obtained from $n-i$.

## Lower bounds

If $K\in D^{\ge n}$ and `le ℓ X (n - 1) A` holds, `ordinary_of_le` puts $A$
in $D^{\le n-1}$. Ordinary orthogonality makes every map $A\to K$ zero in the
ambient category. The full subcategory inclusion is faithful, so this proves
`ge ℓ X n K` in `ge_of_ordinary`.

Conversely, suppose `ge ℓ X n K` holds and $\dim X\le d$. Set $m=n-d-1$ and
$A=\tau^{\le m}K$. By `ordinary_truncations` we can test the middle lower bound
on $A$. Indeed, $m=(n-1)-d$, so `le_of_ordinary` gives `le ℓ X (n - 1) A`.
The truncation map $\iota\colon A\to K$ must therefore be zero. Since
$A\in D^{\le m}$, the universal property `to_truncLE_obj_ext` makes
postcomposition with $\iota$ injective on endomorphisms of $A$. The identity
and the zero endomorphism have the same composite, so $A$ is zero. Now
`isGE_iff_isZero_truncLE_obj` gives $K\in D^{\ge m+1}=D^{\ge n-d}$, as
claimed in `ordinary_of_ge`.

## Dimension at most zero

Taking $d=0$ identifies the two middle bounds with their ordinary counterparts.
For every integer $n$, `hasMiddleCut_of_dim_le_zero` uses the ordinary triangle
$$
 \tau^{\le n}K\longrightarrow K\longrightarrow \tau^{\ge n+1}K
 \longrightarrow (\tau^{\le n}K)[1].
$$
Both truncations belong to `Db ℓ X`. By `le_of_ordinary`, $\tau^{\le n}K$
satisfies the middle upper bound at $n$. By `ge_of_ordinary`, $\tau^{\ge n+1}K$
satisfies the middle lower bound at $n+1$. The three maps in the triangle and
`triangleLEGE_distinguished` thus give all the data of
[`HasMiddleCut`](TStructure.md). The argument also applies to the empty scheme.
