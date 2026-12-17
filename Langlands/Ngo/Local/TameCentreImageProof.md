# Proof of the centre comparison on tame points

`tameCentreImage` proves `TameCentreImageStatement`, the comparison of
central constants and the auxiliary inclusion in the coordinates of
`TameTorusQuotient`. It gives the torus calculation for Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.4–7, pp. 51–53.

Choose a preimage $g$ of $s$ in $I$. The exponent condition on $s$
ensures every Weyl image is a nonnegative power of $s$, so every
cocharacter action is a power of that of $g$. The inverse coweight
convention makes the pairing invariant under the simultaneous action
of $g$ and $s$. Thus `tameQuotient` gives the required unique quotient.
The auxiliary Weyl equivalence preserves the image condition and the
exponent, so the same argument applies there.

For naturality, represent $f(p)$ by a cocharacter $y$. The auxiliary
cocharacter is the functional $y\circ r$ on auxiliary characters, where
$r$ is restriction. Restriction commutes with the orbit sum $N$ and
the weighted sum $W$ by `restrict_cyclicSum` and `restrict_cyclicWeight`.
The valuation formula pulls back along $r$, and so does the leading-term
formula because $r(\ker N_1)\subseteq\ker N$. This proves
`tameAuxiliary_natural`.

For a central constant $\chi$, the valuations vanish and the leading
terms are $\chi(x+Q)$ by `tame_constant_spec`. Using `cocharacter_torsion`
and `character_torsion`, this says the value in the quotient is $[y]$
exactly when $[y]$ is torsion and

$$\chi(x+Q)=\zeta^{\langle W x,y\rangle}$$

for all $x$ representing torsion classes. Substitution of $y=0$ gives
`tameCentre_kernel`. For the image, `cyclicCentreImage` identifies
$\ker F$ with characters pulled back from the torsion of $X/Q$ via
this same pairing. Every such character extends to a character of
$X/Q$ by `imageDual` over the algebraically closed field. Conversely
restricting any central constant to torsion gives the required pullback.
This proves `tameCentre_image`.
