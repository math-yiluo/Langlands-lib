# Transfer terms in a measured unipotent sum

Arthur, *A stable trace formula I. General expansions*, §7 (7.3), p. 94, writes the endoscopic elliptic coefficient as a sum of proper transfers and a residual term in the quasi-split case. The module specializes the Library recursion `coefficientRecursion` to the unipotent part and expands the inner expression used in *A stable trace formula II. Global descent formulas*, (2.8). The identity on the whole basis uses the extended coefficient functions of `CoefficientFamilies`.

The part `χ.identityPart S` is defined by `existsUnique_unipotentPart`. For a coefficient family $C$, the finite type `C.UnipotentRow` is the disjoint union of the support of the lower elliptic coefficients over this part and, when the group is quasi-split, the support of the residual coordinates there. A proper term retains its auxiliary preimage even when several terms have the same transfer label. `unipotentCoeff` includes the proper weight for such a term. For a residual term it is the residual coefficient. Every `unipotentLabel` belongs to the extended unipotent support, and under `EllipticInputs` it also belongs to the extended elliptic set.

For an invariant unipotent label $b$, `aEndEll_unipotent` expands its coefficient as

$$
  a_{\mathrm{ell}}^{\mathcal E}(b)=
  \sum_x c_x\,\Delta(\delta_x,b).
$$

The same row type works for all $b$ by uniqueness of the unipotent part. In `MeasuredOrbit.atLabel_transfer` this identity is substituted into the measured sum at an ambient invariant label $e$. The possible nonzero line scalars form a finite set by conjugacy of the normalized lines. Thus the two finite sums can be interchanged. The contribution `transferRow` of $x$ is $c_x$ times the measured sum applied to the transfer vector of $\delta_x$, retaining both the line scalars and the inverse rational component order.
