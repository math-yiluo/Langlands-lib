# Two circles and the phase of the alternating numerator

`Langlands.Endoscopy.Real.MixedUnitary.binary_calculation` proves `BinaryStatement` by evaluating the entries of `MixedUnitaryFactors` for $a=b=1$. It uses neither `ReductionStatement` nor a spectral normalization. It verifies an algebraic consequence of explicit entries. The identification of those entries with the absolute transfer factor for the pinned groups has the same scope as in `MixedUnitaryFactors`.

Let $x,y$ be arbitrary unit complex numbers with $x^2\ne y^2$. Let $l,h$ be the even angular exponents of the two circle parameters before twisting. Let $e,f$ be the angular exponents of the two embedding characters, and put $P=l+e$, $Q=h+f$. By the mixed condition $P-Q$ is odd. In the assignment $(x,y)$ the norm is $(-x^2,-y^2)$ because $J^2=-1$. The chosen torus lift is $(-ix,iy)$ and we use it also as the reference, so the relative orbit pairing is one. The two one-dimensional character values are $(-ix)^l$ and $(iy)^h$, equivalently $(-x^2)^{l/2}$ and $(-y^2)^{h/2}$.

Write $r=x^2/y^2-1$. The values in `binaryEntries` are

$$
 \epsilon=-i,\qquad \Delta_I^{\rm new}=1,\qquad
 \Delta_{II}=\frac{r/(-i)}{|r/(-i)|},\qquad
 \Delta_{III}^{-1}=(-ix)^{e-1}(iy)^{f+1},\qquad \Delta_{IV}=|r|.
$$

The Jacobian is $4$ and the full determinant ratio is $4|r|^2$. `binaryEntries_absolute` expands the products over the two positions and the single cross root, computes the torus lift, and verifies all the `Absolute` equations. Each possible minus position has the ratio of a nonzero lift to itself. This holds too with $x$ and $y$ exchanged.

`binaryTerm` multiplies `Entries.pullback` by the two character values. The proof of `binaryTerm_eq` cancels the measure factors and combines $|r|^2=r\overline r$ with $\overline r=y^2/x^2-1$ to obtain

$$
 \Delta_{II}/\Delta_{IV}=-i x^2/(x^2-y^2).
$$

Combining integer powers of the nonzero lift coordinates now gives

$$
 B(x,y)=(-i)^{P-Q}xy\frac{x^P y^Q}{x^2-y^2}.
$$

The two stable classes give exactly the two terms in `binary_sum`,

$$
 B(x,y)+B(y,x)=(-i)^{P-Q}xy\frac{x^P y^Q-x^Q y^P}{x^2-y^2}.
$$

`closed_pair` computes both order-two determinants and the phase in `closed`. If $P<Q$, swapping the columns reverses the numerator sign, and $(-i)^{Q-P}=-(-i)^{P-Q}$ by oddness. Thus the result is `closed` with the larger exponent first in either ordering. The final theorem derives oddness from the `Datum` fields and applies the two entry checks and the sum identity.

For example $l=h=f=0$, $e=1$ gives $-i xy(x-y)/(x^2-y^2)$, with no choice of component for $x$ or $y$. The sign uses the Artin combination of AGIKMS Appendix F and the embedding exponents of Mok (2.1.10), via the individual formulas and conventions explained in `MixedUnitaryFactors`.
