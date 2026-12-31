# The positive form under a twist of smooth induction

Let $G$ be a unimodular locally compact nonarchimedean group with $P$ closed and $P\backslash G$ compact. Suppose that an automorphism $e$ preserves Haar measure on $G$ and restricts to $a$ on $P$. Write $t$ for the Haar character of $a$, so that multiplying the pushed-forward measure by $t$ recovers Haar measure.

`exists_twisted_form` applies to an injective intertwining map into smooth induction. It assumes the ordinary pointwise coefficient pairing transforms under left translation by $P$ by the full modular character. On the image, the pairing of transformed vectors evaluated at $e(x)$ must be $t$ times the original pairing evaluated at $x$.

The proof uses the Bruhat functions and comparison of integrals in `Langlands.Representation.Induction.CompactQuotientDuality`. Choose a nonnegative continuous compactly supported density $\beta$, positive near the identity, with

$$\int_P \beta(p^{-1}x)\,dp=1.$$

Comparison with a common auxiliary function shows independence of the density for the integral of any continuous pairing with the required covariance. Right translates of the density have the same normalization. This gives the ordinary invariant form by `integralInvariantPositiveForm_of_pos`, which is pulled back along the injection.

The change of variable $x \mapsto e(x)$ in the integral of a transformed pairing replaces the density by $t\,\beta(e(x))$. The change of variable on $P$ cancels $t$ in its normalization, as `changed_density` shows. Density independence now proves the extra isometry. No invariant choice of compact subgroup is required.
