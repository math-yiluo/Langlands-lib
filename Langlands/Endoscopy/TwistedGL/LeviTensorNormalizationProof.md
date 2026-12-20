# Whittaker normalization of the twisted Levi tensor

`Langlands.Endoscopy.TwistedGL.leviTensorNormalization` proves
`LeviTensorNormalizationStatement`. The normalization comes from Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§1.9, p. 28. There the identification on the standard module of the Levi
is normalized before passage to the quotient. See also Lemma 3.4.1(2),
p. 70, and the right rectangle on p. 72. The proof here treats the
algebraic step on the Levi under `HasWhittakerBlocks`.

## The Whittaker line

Write $t(x)=\bigotimes_i x_i$ and let $\chi_i$ be the entrywise Whittaker
character of the $i$-th block. At parameter zero the determinant twists
are trivial. Thus `mem_iff` tests membership of a linear functional
$\ell$ in the Levi Whittaker space $L$ by the identity

$$
\ell\bigl(t((\pi_i(g_i)x_i)_i)\bigr)
  = \left(\prod_i\chi_i(g_i)\right)\ell(t(x))
$$

for all tuples of upper unipotents $g$ and vectors $x$. Testing pure
tensors suffices by `PiTensorProduct.ext`.

Choose a generator $\Omega_i$ of each block Whittaker line and $x_i$
with $\Omega_i(x_i)\ne 0$. The linear map `tensorContraction` gives
$\omega(t(y))=\prod_i\Omega_i(y_i)$. Multiplying the block identities
shows that $\omega\in L$, and $\omega(t(x))\ne 0$.

Fixing all entries of $y$ except the $i$-th gives a linear functional in
that entry. Taking $g$ supported in the $i$-th block in the displayed
identity proves that this slice is a block Whittaker functional
(`slice_mem`). The slices of $\omega$ and $\ell\in L$ at the same tuple
are therefore $d\Omega_i$ and $e\Omega_i$. Whenever the first slice is
nonzero, the second is $e/d$ times the first.

`levi_line` applies `multilinear_eq_mul_of_slot_comparisons` to the two
multilinear forms obtained by composition with $t$. Starting at $x$, the
lemma propagates the ratio $a=\ell(t(x))/\omega(t(x))$ one coordinate
at a time. If the next value of the first form vanishes, adding the
old coordinate to the new one gives a nonzero value, and linearity
recovers the desired equality by subtraction. Thus
$\ell(t(y))=a\omega(t(y))$ for every $y$, whence $\ell=a\omega$ on the
tensor product. This argument works for infinite-dimensional factors.

## Pullback through the identification

Let $J$ be the linear equivalence given by pinned reversal, reindexing
by $w$, and transport along the shape and block equalities. For a family
$e_i:\pi'_i\simeq\pi_i$ write $M(e)=\bigotimes_i e_i$. Then
`leviIdentification` acts by $M(e)J$. To see that precomposition by
this operator preserves $L$, pull a functional back in four steps.

1. Each $e_i$ intertwines the block action, so the pure tensor identity
   passes through $M(e)$ (`pull_map`).
2. Substituting the given equalities reduces the transport to the
   identity (`pull_cast`).
3. Reindexing reads the old entry $w^{-1}(i)$ at the new index $i$.
   Reindex the unipotents in the same way. The product of character
   values is unchanged by this bijection (`pull_reindex`).
4. For the pinned reversal, use `upperTwist` on $g_{i^{\rm rev}}$
   in the reversed block. The twisted representation applies the twist
   a second time, recovering the original action by `glTwist_glTwist`.
   The hypothesis $\psi(c x)=\psi(x)$ gives equality of character values
   by `entrywiseCharacter_upperTwist`. Reversing the product finishes
   `pull_theta`.

The involution used in the last step is the field automorphism $c$.
The reindexing argument requires only that $w$ be a permutation.

## Fixing the scalar

For two families $e,e'$, the endomorphism $e_i(e'_i)^{-1}$ of the target
block is scalar by `HasWhittakerBlocks`. Write $e_i=d_i e'_i$. By
multilinearity on pure tensors, $M(e)=(\prod_i d_i)M(e')$
(`tensor_smul` and `proportional`). Conversely, any nonzero scalar can
be introduced in one block by composing with multiplication by a unit
(`rescale`). Since the total rank is positive, the block containing
coordinate zero is available.

Start with the given family $e_0$. The pullback calculation and the
line property give $\omega M(e_0)J=a\omega$. Both $J$ and $M(e_0)$
are surjective, the latter by `PiTensorProduct.congr`. Hence $a\ne 0$,
since otherwise $\omega$ would vanish everywhere. Multiplying the
chosen block map by $a^{-1}$ gives a family satisfying `IsLeviNormalized`.

For any normalized family $e$, its nonzero fixed functional is $b\omega$
for some $b\ne 0$. Cancelling $b$ shows that $M(e)J$ fixes $\omega$
under pullback and hence fixes every member of $L$. If $e'$ is also
normalized and $M(e)=dM(e')$, evaluate both composites against $\omega$
at a vector $y$ with $\omega(y)\ne 0$. This gives
$\omega(y)=d\omega(y)$, so $d=1$. Thus `normalize` gives equality of
the tensor maps themselves. Individual block maps can still be rescaled
by units with product one.
