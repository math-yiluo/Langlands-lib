# Matching extension labels in chamber coordinates

Fix a chamber $C$, full centralizer coordinates $Y$ as in `SignBlock.FullSigns`, a reference sign vector $z$ and an oriented class $X$. Write $q$ for `parameterComponent`, $p$ for `Y.proj`, $y_X$ for the support signs and $b$ for `stableWeight (C.descending hn) - torusRho m`.

## Connected label and extension fibre

`Frame.extensionLabel` pulls the character indexed by $y_X/\mathrm{alternating}(m)$ back to $\ker q$ along $p$. It is independent of $Y$ by uniqueness of the full coordinates. Its value on $Y(r,1)$ gives the alternating packet coefficient in the column determined by $r$. In `extensionLabel_kernel`, given discrete matching data, a chart, blocks, an ordered presentation witness and an identification of the special centralizer with $\ker q$ preserving the underlying matrices, this calculation holds on the entire special centralizer. The proof uses surjectivity of the ordered sign parametrization, `FullSigns.equiv_one` and `supportComponent_apply` at the unsigned ordered exponent.

`Frame.extensionEquiv` takes an extension $\rho$ of that label to the full parameter centralizer to an extension $T_\rho$ of the compact torus character of weight $b$. Since $(p,q)$ is bijective, `realEllipticLabel` gives existence and uniqueness of the equivalence satisfying `MatchesLabel`. The resulting equivalence also satisfies `MatchesPairing` for any normalized pairing. Twisting $\rho$ by a character of the component group multiplies the value of $T_\rho$ at $(u,a)$ by that character at $a$.

## Evaluation on opposite components

`extendedEntry` uses the same half-dimension sign, signed orders with prescribed pullback of the target signs, and denominator as `twistedEntry`. Its numerator evaluates the torus extension at the pulled-back circle point and a specified component. By `EllipticExtension.evaluate` the component character factors out of the finite sum. Specializing `MatchesLabel` at the torus identity gives

$$
 \rho(Y(r,a))\, T_\rho(1,a^{-1})
 = \operatorname{signLabel}_m(y_X/\mathrm{alternating}(m))(r).
$$

Thus `Frame.opposite_entry` recovers the alternating coefficient times `twistedValue` for every choice of $\rho$. The inverse component implements the matching convention in `RealEllipticLabelStatement`. This is an identity of scalar expressions with total division. It constructs no extension of a discrete series representation and makes no assertion of regularity at singular points.
