# The power change of variables on the positive reals

Let $\alpha$ be any multiplicative Haar measure on the group of positive reals. For a function $f$ with values in a real normed vector space and a positive integer $n$, `kpSplitIntegral_eq_pow` gives
$$
  \int f(t)\,d\alpha(t) = n\int f(t^n)\,d\alpha(t).
$$
The logarithmic homeomorphism `kpSplitLog` has inverse `PositiveRealTorus.expUnit`. It carries multiplication to addition, so `InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul` identifies the image measure as an additive Haar measure on the real line. The power map becomes scalar multiplication by $n$. Applying `Measure.integral_comp_smul_of_nonneg` in dimension one gives `kpSplitIntegral_pow`, the formula for the integral of $f(t^n)$ with factor $n^{-1}$. Multiplication by $n$ then gives the displayed identity.

The formulas use the Bochner integral with its zero value on nonintegrable functions. In the inverse-factor formula Lean also allows $n=0$ with $0^{-1}=0$. No integrability conclusion is drawn from either identity.
