# Raw comparison at a quarter turn and a shear

Work over $\mathbb Q$ with trivial central data and a finite set $S$ containing the real and dyadic places (`hS : essentialPlaces ℚ ⊆ S`). The constructions of the groups, slice and rational orbits use `CentralizerStatement`, `Hilbert90Statement`, `RestrictedProductStatement` and `JordanStatement`.

`RawQuarterTurn` specializes the measured input of Arthur, *A stable trace formula I*, §2, (2.4), to the explicit rational element $p$ in $SL_2\times SL_2$. The lift-to-basis ratios come from §1, (1.4), p. 19. Formula (1.6), p. 21, concerns compatibility of the ratios for the ordinary summands of a single strongly regular stable sum. The ordinary germ transport between the two groups (`GermTransport`) and the comparison at singular elements on matching tests (`MatchesMeasure`) are additional local hypotheses here.

For fixed ordinary germ transport $R$ and raw functions $F,B$, the witnesses $y,m,n,b,d,z$ are chosen together. The pure unipotent representative $y$ must have the same local unipotent factor class as the model shear and meet `modelLevels`. The quotient measures $m,n$ at $p,y$ have nonzero lift-to-basis ratios $b,d$ respectively. The same invertible scalar $z$ must satisfy $I_m(f)=z I_n(t)$ for every pair of tests with matching normalized regular germs and enter the raw formula

$$
F(p,m)=w(c)\,|\operatorname{Stab}_S(p)|^{-1}\,B(y,n)/z.
$$

Here $w$ is the ellipticity and outside-level indicator for the split levels, and the stabilizer is that of the rational pair in the rational component group. The division records inverse scaling of the raw coefficient with the ordinary orbital integral. Matched measures correspond to $z=1$. `of_shear` allows the explicit model shear itself, using its integral level calculation.

`RawQuarterTurn.identify` also assumes conjugation compatibility, ordinary germ transport with the indicated basis, central projection (2.6) at the ambient label and a unipotent raw source for the model family at `modelLevels`. The raw source gives hyperspecial levels and projection at the admissible elliptic unipotent shear label. The unipotent class theorem identifies the label of $y$ with that of the shear. The measure comparison for a transported basis gives both the equality of the ambient form with the transported shear coordinate and $b=zd$. Isolation evaluates the two projections as $F(p,m)b$ and $B(y,n)d$. The indicator and pair stabilizer order are one, so the raw formula gives equality of the projected coefficients. This is the coefficient calculation underlying the specialization of Arthur, *A stable trace formula II*, §1, (1.4). The ordinary raw formula, the germ and basis assumptions, and the projection inputs remain hypotheses.
