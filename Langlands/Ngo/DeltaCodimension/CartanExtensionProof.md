# Extending the split Cartan and twisted coordinates

`Langlands.Ngo.DeltaCodimension.cartanExtension` proves
`CartanExtensionStatement` from `GeometricJets`. It treats a field map
$\varphi:k\to K$ and the Weyl action on the dual of the scalar extension
of the character lattice $X$.

## The fixed space

Write $V_k=(k\otimes_{\mathbb Z}X)^\vee$ and similarly for $V_K$.
Choose an integral basis $B$ of $X$. The equivalence
$e:K\otimes_k V_k\to V_K$ sends the extension of `cartanBasis k B` to
`cartanBasis K B`. Evaluation on any character $x$ satisfies

$$
e(1\otimes v)(1\otimes x)=\varphi\bigl(v(1\otimes x)\bigr).
$$

Indeed, on each dual basis vector both sides give the image in $K$ of
the corresponding integral coordinate of $x$. Applying the same identity
to $w^{-1}x$ and using `Local.lieAction_apply` shows that $e$ intertwines
the Weyl actions. In particular it carries the kernel of
$1\otimes(w-1)$ onto the fixed space in $V_K$. Since $K$ is flat over $k$,
`LinearMap.tensorKerEquiv` identifies this kernel with the extension of
the fixed space in $V_k$. Both the ambient dimension and the fixed-space
dimension are therefore preserved, giving the conductor equality.

## Twisted bases and jets

For a twisted basis $E$, take $H_a=e(1\otimes E_a)$ and keep its shifts
$s_a$. Injectivity of $\varphi$ preserves the order of the primitive root.
The identity $\zeta^{s_a} w E_a=E_a$ passes to $H_a$ by moving the scalar
through the tensor product and using the intertwining identity.

For a root $i$ and degree $j$, `jet_coeff` computes the linear form on each
coordinate vector of a jet of length $N$. It is zero if
$\lfloor j/\ell\rfloor\ge N$, where $\ell$ is the period. Otherwise the
contribution at index $a$ uses the coefficient at $\lfloor j/\ell\rfloor$
when $s_a=j\bmod\ell$. The multiplier is evaluation on the root character,
so the corresponding multiplier for $H$ is its image under $\varphi$.
The two linear polynomials thus evaluate to the same element of $K$ at
the given jet. The ideals of the two scheme points are evaluation kernels.
This gives the same vanishing tests below each prescribed order and the
same nonvanishing test at that order, including at level zero.

## Polynomial substitution

The basis $H$ is already fixed when a second integral basis $C$ is chosen.
Its ordinary coordinates in `cartanBasis K C` are evaluations on the
characters $C_j$. The evaluation formula therefore applies to every entry
of the twisted substitution matrix, including its unchanged factor
$u^{s_a}$. Mapping power series coefficients commutes with the expansion
$t\mapsto u^\ell$ by `PowerSeries.map_expand`. On the substitution side,
`MvPolynomial.eval₂_comp_left` and `MvPolynomial.eval₂_map` move the
coefficient maps through evaluation. The matrix calculation identifies the
images of the variables, and `CompatibleGenerators` identifies the mapped
generator polynomials in basis $C$. This yields `IsTwist` over $K$ for the
coefficientwise image of the supplied twisted polynomials.
