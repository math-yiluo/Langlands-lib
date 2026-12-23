# The ordinary elliptic SL₂ product from the root cover

This computation compares the quadratic example of Langlands and Shelstad,
*On the definition of transfer factors*, §1.1, with the root-cover
comparison of Kaletha, *Covers of reductive groups and functoriality*,
(4.3.3)–(4.3.4) and the proof of Proposition 4.5.1. It uses the multiplication
embedding of the norm-one torus $S$ of $E=F(\sqrt d)$ and the upper pinning
of scale $t$. Assume characteristic zero and `LocalClasses d` for the
quadratic quotient and orbit signs. Fix an embedding $E\to K$ into a
separable closure.

## Descent and the two classes

`tateDeltaZero` is `tateRoot` on the section at $z\in S(F)$ times
$D(\delta)=|\operatorname{tr}(\delta)^2-4|^{1/2}$ for the specified
absolute value. It vanishes off the matching regular locus. On a match,
write $p$ for any lift of $z$, $A$ for `pinnedClass` and $B$ for `liftClass`.
With $\epsilon$ the quadratic character on $H^1(F,S)$ from `TateRoot`,
`tateDeltaZero_lift` gives

$$
\Delta_0(z,\delta)=\epsilon(A)\epsilon(B)D(\delta).
$$

Indeed, changing the section to $p$ contributes the sign of $B$ and this
sign squares to one. `tateDeltaZero_auxiliary` evaluates the same identity
on the pullback to $E^\times$, with both sides multiplied by the auxiliary
character at the extension unit.

For a representative $x$ of the second coordinate of $p$, use the oriented
$a$-datum of scale $\operatorname{im}(x)$. The upper rational presentation
provides a splitting class on the preimage torus in the simply connected
cover. `invariant_image_iff` supplies a relative class there as well.
`pinnedClass_from_invariants` identifies the quotient of their images with
$A$ by the formula for `rootBoundary`. Over a nonarchimedean local field,
for a continuous group homomorphism with dense image in the absolute Galois
group, `tateDeltaZero_from_values` uses `lift_factors` to give values of
$\Delta_I$ and $\Delta_{III_1}$ whose product replaces $\epsilon(A)$ in
the displayed formula. This is an existence assertion for those values.

## Classical choices and transfer

`tateDeltaZero_classical` gives the coordinate comparison for any `IsChi`
character, any compatible torus character and any rational scale. It uses
`pinnedRoot_comparison` on the section, whose lift sign is one.
`tateDeltaZero_ls` identifies the result with `TransferFactor.SL2.deltaZero`
for each `SL2.Choice` satisfying `IsChoice`, `CocycleLaw` and `BaseChange`
with `IsChi`, as in [the eigenvalue calculation](../TransferFactor/SL2.md).
These hypotheses include existence of a comparison value at the identity.
The result does not construct such a choice. The proof obtains the separate
terms from `sl2Transfer` using any complex square root of the norm sign of
$-1$ and handles nonmatches by the zero convention.

For the particular scale $\operatorname{im}(x)$, `tateDeltaZero_ls_terms`
identifies the splitting sign with `splittingValue`, $\Delta_{II}$ with
`rootChi` at $p$, $\Delta_{II}\Delta_{III_2}$ with $\epsilon(B)$, and
$\Delta_{IV}$ with $D(\delta)$. This uses `deltaII_of_representative` and
`rootChi_comparison` with the inverse restriction character.

For $L^2=\kappa(-1)$, `tateDeltaZero_whittaker` identifies
$L^{-1}\Delta_0$ with $\kappa(t)$ times `factor` by evaluating the
Whittaker formula on the section. `transfers_iff_tateDeltaZero` moves the
pinning scalar inside the sum of the two weighted orbital integrals for
the given measures. `transfers_iff_ls` substitutes the classical product
under the same choice hypotheses as above. Both are equivalences of
transfer equations for the given functions and require no existence
assumption on a transfer.
