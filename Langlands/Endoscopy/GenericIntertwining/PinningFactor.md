# Determinants for the simultaneous change of additive character

This calculation isolates the spectral multiplier in passing between (S1) and (S1′) in AGIKMS, arXiv:2410.13504v3, §2.6 pp. 51–52. It treats the Weil–Deligne representatives of the gamma factors. The comparison with gamma factors defined via local coefficients is a separate input.

Work over a nonarchimedean intermediate field $E$ in a common closure, with a normalized reciprocity family, an epsilon system and self-dual measures for the chosen additive character and its trace pullbacks. Choose $w$ mapping to $-1$ by reciprocity. For a graded pair $a$, `det` is the determinant of its underlying Weil action at $w$, and `grade` uses the spectral gamma expression for the pair and the indicated weight.

`det_twist` proves that twisting by any complex spectral parameter leaves this determinant at $w$ fixed. Indeed the normalized reciprocity law expresses the twist character there as the exponential of a multiple of $\log|-1|=0$. The twist of the genuine class in the exact Grothendieck group is represented by the ordinary scalar twist. Its operator at $w$ is unchanged.

Replacing $\psi$ by $\bar\psi$ leaves the measure unchanged. Applying `epsilon_neg` to the twisted class and keeping the invariant-quotient correction fixed gives `epsilon_opposite`. Both Euler denominators are unchanged as well, so `grade_opposite` multiplies the gamma expression by `det`. This proof uses multiplication identities even at zeros of denominators, with Lean's total division convention.

For a list $l$ of graded pairs and an inversion list in $x$, `pinningFactor` is

$$
 \frac{\prod_{a\in l}\det(a(w))}{\operatorname{baseSign}(w,x)}.
$$

`product_opposite` multiplies the gamma identities along $l$. Combining this with `InversionField.weyl_conjugate` proves `shahidi_opposite`. The conjugate scalar is `pinningFactor` times the original scalar at every argument. This uses the conjugate character in the Weyl constant as well as in the grades. Using the original Weyl constant in (S2′) would lose the denominator of the displayed multiplier.
