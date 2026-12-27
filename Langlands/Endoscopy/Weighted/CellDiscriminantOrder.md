# Local discriminant exponents of integral chamber cells

For an integral regular parameter $b$ and a local family $U$, `cellOrder`
is the nonnegative integer $n$ such that every toral representative $Y$ of
$b$ satisfies
\[
  v\left(\prod_{\alpha}d\alpha(Y)\right)=n.
\]
The product uses all absolute roots of the ambient group of $U$. The
valuation on the separable closure extends the normalized base valuation.
For one representative, `RegularParameter.integralRootOrders` on the full
root set gives integral orders for the two complementary products. Adding
them gives $n$. The ordinary charts identify every representative's full
product with the image of the same Lie discriminant, evaluated at the
distinguished ordinary class. This proves independence of the representative.

For any representative with order $n$, regularity implies that the base
discriminant is nonzero. Its integer order maps to $n$ in the extended
valuation. The normalization of the absolute value and the nonnegative
square root in `halfDensity` therefore give
\[
  U.\mathrm{halfDensity}(b)^2 q_F^n=1,
\]
where $q_F$ is the cardinality of the residue field. Squaring works for
both parities of $n$.

Projection from the endoscopic Levi orbit to the original Levi orbit keeps
the toral representative. Thus `retained_cellOrder` identifies this exponent
with `retainedOrder` on the quotient chart representing the parameter.
At an auxiliary place `originalOrder` gives the exponent from its recorded
toral point, and `originalFactor_sq` uses the residue cardinality of that
place. These are local identities and require no degree formula for a list
of places.
