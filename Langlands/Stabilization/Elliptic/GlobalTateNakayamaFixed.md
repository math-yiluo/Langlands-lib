# Idele classes tensor cocharacters as fixed points of the adelic quotient

The module `GlobalTateNakayamaFixed` proves two properties of the evaluation map
`evalTensor F T E hs` $:C_E\otimes X_*(T_E)\to T(\bar F\otimes_F\mathbb A_F)/T(\bar F)$
of `GlobalTateNakayamaLevel`, for a torus $T$ over a number field $F$ split over a finite
extension $E\subseteq\bar F$:

- `evalTensor_injective` (assuming the underlying scheme of $T$ is affine): the map is
  injective;
- `exists_evalTensor_eq` (assuming $E/F$ Galois and $T$ a torus): every point $m$ of the
  quotient fixed by all $\sigma\in\mathrm{Gal}(\bar F/F)$ with $\sigma|_E=1$ is
  $\mathrm{evalTensor}(t)$ for some $t$.

Together they identify $C_E\otimes X_*(T_E)$ with the $\mathrm{Gal}(\bar F/E)$-fixed points
of $T(\bar F\otimes\mathbb A_F)/T(\bar F)$, which is the form in which the construction of
Kottwitz (1986), §2, uses the coefficients $C_E\otimes X_*(T)$.

## Coordinates

For $T$ split over $E$, `AdelicLocalization.evalEquiv` identifies points of $T$ over an
$E$-algebra with units tensor cocharacters. The module transports idele classes through
this identification:

- `untensorUnit` inverts the tensor description of ideles of $E$ as units of
  $E\otimes_F\mathbb A_F$ (`untensorUnit_tensorUnit`, `tensorUnit_untensorUnit`);
- `unitClass`, `coordClass` and `pointClass` send a unit of $E\otimes_F\mathbb A_F$, a
  unit tensor a cocharacter, and a point of $T(E\otimes_F\mathbb A_F)$ to
  $C_E\otimes X_*(T_E)$;
- `evalTensor_coordClass` and `evalTensor_pointClass`: evaluating the class of a point
  gives that point, extended to $\bar F\otimes\mathbb A_F$, modulo diagonal points;
- `pointClass_surjective`: every element of $C_E\otimes X_*(T_E)$ is the class of a point;
- `pointClass_const` (and `pointClass_const_evalEquiv`): points of $T(E)$ have trivial
  class, since principal ideles are trivial in $C_E$.

## Injectivity

If $\mathrm{evalTensor}(\mathrm{pointClass}(y))=1$, the extension of $y$ to
$\bar F\otimes\mathbb A_F$ is a diagonal point $p\in T(\bar F)$. `upRing_mem_range` shows
that an element of $E\otimes_F\mathbb A_F$ whose image in $\bar F\otimes_F\mathbb A_F$ lies
in $\bar F\otimes1$ already lies in $E\otimes1$; its proof uses that
$\mathrm{Gal}(\bar F/E)$ fixes the image and that the fixed elements of $\bar F$ are $E$.
Applied coordinatewise (through `Lie.exists_affineMap_eq_of_affineMap_eq` for the affine
scheme of $T$), $y$ comes from a point of $T(E)$, so its class is trivial by
`pointClass_const`. `geometricDiagonal_injective` records that the diagonal
$T(\bar F)\to T(\bar F\otimes\mathbb A_F)$ is injective.

## Fixed points

Let $m$ be the class of $P\in T(\bar F\otimes\mathbb A_F)$, fixed by
$\mathrm{Gal}(\bar F/E)$. For such $\sigma$, $P^{-1}\,\sigma(P)$ is a diagonal point
$c(\sigma)\in T(\bar F)$; choosing $c$ through the locally constant map
$\sigma\mapsto\sigma(P)$ makes $c$ locally constant on $\mathrm{Gal}(\bar F/F)$.
`conjugate_diagonal` (Galois conjugation commutes with the diagonal) and injectivity of
the diagonal give the cocycle identity for $c$ on the kernel of restriction to $E$.

`kernel_coboundary` is Hilbert's Theorem 90 for the split torus $T_E$ in this form: a
locally constant function $c$ on $\mathrm{Gal}(K/F)$ (for $K/E$ Galois) that is a cocycle
on the kernel of restriction to $E$ is a coboundary there, $c(\sigma)=b^{-1}\sigma(b)$ with
$b\in T(K)$. The proof identifies the kernel with $\mathrm{Gal}(K/E)$
(`towerRestrictionKernelEquiv`) and $T(K)$ with the $K$-points of the base change $T_E$
(`GaloisPointComparison.coefficientBaseChangeEquiv`, compatible with conjugation). The
transported cocycle is locally constant, hence trivial on some open subgroup, and
`GroupScheme.TorusH1.split_coboundary_of_finite` (Hilbert 90 for a split torus) makes it a
coboundary.
Then $P'=P\,b^{-1}$ (with $b$ embedded diagonally) is fixed by $\mathrm{Gal}(\bar F/E)$,
so by `AdelicLocalization.fixed_point` it comes from a point $y$ of
$T(E\otimes_F\mathbb A_F)$. Since $P'$ and $P$ have the same class, $\mathrm{pointClass}(y)$
evaluates to $m$.
