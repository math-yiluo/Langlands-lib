# Stable sources of unipotent transfer rows

This is the source expansion for applying the recursion of Arthur, *A stable trace formula I. General expansions*, (7.3), in the measured descendant of *A stable trace formula II. Global descent formulas*, (2.8) and §6. The calculation applies to a coefficient case $A$ of a resolved system. For its use in noncentral descent, $A$ is the smaller problem on the descendant, whose elliptic comparison is available by induction.

`UnipotentSource.Index A` keeps the following occurrences independently of the vanishing of the coefficients.

* For a proper representative it retains the stable auxiliary index and its image in the identity part of the extended basis of $A$. The lower index must be elliptic and admissible.
* In the quasi-split case it also retains each stable elliptic index of $A$ in that part.

The corresponding `label` in the first case uses the actual auxiliary problem supplied by `lowerFamilies`, and in the second uses $A$. The residual label is admissible by the identity-part criterion. Both problems belong to the resolved system. If the auxiliary transfers have `ToralImages`, the identity part is preserved across each image, so both kinds of source labels belong to the unipotent stable basis. This extra hypothesis is used only for `label_unipotent`.

Assume `A.C.EllipticComparison`. Each nonzero lower coefficient determines a proper occurrence by the support part of the system. For the residual, nonvanishing gives extended ellipticity by the coefficient recursion. Admissibility on the identity part and the support assertion of elliptic comparison then give stability. This defines `index` on the finite transfer rows. It is injective because both summands retain all original data. By `Uses`, the proper lower coefficient is the stable coefficient of its label. The residual has this description by definition. Thus `range_index` identifies the image with the support of the **unweighted** stable coefficients and `finite` proves this support finite. The theorem `sum` multiplies each coefficient by the actual auxiliary weight or by one in the distinguished case, evaluates any function of the extended image, and extends by zero to the whole source index. Distinct preimages of the same transfer label contribute separately.
