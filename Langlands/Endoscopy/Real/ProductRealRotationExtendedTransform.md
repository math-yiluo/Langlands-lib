# The comparison with independent extension choices

Fix full chamber coordinates $Y$ on the parameter centralizer and reference signs $z$. `Frame.RowExtensions` chooses an extension $\rho_X$ of `extensionLabel` independently at each oriented class $X$. `rowExtensionsEquiv` identifies this space with the arrays of characters $\nu_X$ of the two-element component group. It uses `extensionEquiv` followed by extraction of the component character of the matching torus extension via `ellipticExtensions`. In particular every array of component characters occurs.

Let $a$ be the component on the parameter side and $r$ a vector of plane signs. On a scalar array $f$ the `extendedTransform` is

$$
 D_{\rho,a} f(r) = \sum_X \rho_X(Y(r,a)) f(X).
$$

The sum is a `finsum`. `extendedValue` uses the torus extension on component $a^{-1}$ with the signed orders specified by the support of $X$. In `extendedValue_eq` this is $\nu_X(a^{-1})$ times the twisted scalar at $b=\mathrm{stableWeight}(C.\mathrm{descending}(hn))-\mathrm{torusRho}(m)$.

## Reduction to the alternating transform

Given a chart, orthogonal blocks and an ordered presentation witness, `extendedTransform_eq` identifies $D_{\rho,a} f(r)$ with `alternatingTransform` of $X\mapsto\nu_X(a)f(X)$ at the occurrence column associated to $r$. The proof multiplies `opposite_component` by the inverse component character and uses the group law. For the array `extendedValue`, `extendedTransform_value` sums `opposite_entry` directly. The result is the alternating transform of `twistedValue` and is independent of every extension choice and of $a$.

`extendedTransform_injective` assumes that the support signs biject the oriented classes with the allowed signs. Every occurrence column is represented by some $r$, by surjectivity of `supportComponent` and of the quotient by diagonal signs. Thus alternating inversion gives equality of the rescaled arrays. Each rescaling factor is a unit and cancels.

## The factored comparison

Assume also $m\ne0$, a stable source for the chamber, a target chart realizing the test element with circle coordinates $u$, and injectivity of the indicated eigenvalue list. For any family of splitting characters `extendedTransform_factored_iff` proves that the transformed array satisfies `Chamber.FactoredComparison` exactly when the input is `extendedValue`. The forward construction uses `StableSource.factoredComparison_iff`, the stable weight identity and the twisted comparison at $b$. For uniqueness, choose one section at each $r$. Both arrays transform to the same related sum there, so injectivity applies.

This specializes the comparison of scalar sums to the extension fibres of `ProductRealRotationExtensionLabels`. It does not identify these scalars with distribution characters of representations of a disconnected real group.
