# A pinned factor on the root cover of the elliptic SL₂ torus

For the matrix model of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, use the cover `rootCover` and write $p=(z,[x])$ where $z=a+b\eta$ has norm one, $\eta^2=d$ and $x/\bar x=z^2$. Use characteristic zero and $d$ nonsquare. We implement the rank-one root calculation in Kaletha, *Covers of reductive groups and functoriality*, (4.1.3)–(4.1.4), pp. 55–56, (4.3.3)–(4.3.4), p. 63, and the proof of Proposition 4.5.1, p. 66.

## The lift as a choice of a-data

`rootRepresentative` proves that every representative $x$ has the form $zu$ with $u\in F^\times$, by applying the kernel formula for the Hilbert map to $x/z$. Put $s=\operatorname{im}(x)=bu$, nonzero for a matching pair. By `coverDatum` the difference $x-\bar x$ is $2\eta s$. Hence
$$
 \frac{z^2-1}{x-\bar x}=\bar x^{-1}.
$$
`rootRatio_of_representative` proves this identity and `deltaII_of_representative` applies the conjugation law of `IsChi` to obtain $\Delta_{II}=\chi(x)=\chi_T(p)$.

## Projection and sign

For the pinning with root vector scaled by $t$, `splittingTerm_eq` gives $(2\eta s)t(2\eta)=4dst$ as first diagonal entry. Accordingly `pinnedRoot t p δ` takes the quadratic sign of $4dst$ times `classSign z δ` for a match and vanishes otherwise. The inverse sign in (4.3.3) coincides with the sign for a quadratic character. For this definition a representative of the quotient coordinate is selected. Under `LocalClasses d`, `pinnedRoot_representative` proves that every representative gives the same value. Indeed, with $e(p)=\mathrm{liftSign}(p)=\kappa(u)$ the formula reduces on matching pairs to
$$
  \kappa(-1)\kappa(t)\kappa(b)\,\mathrm{classSign}(z,\delta)\,e(p).
$$
This yields the genuine transformation law and multiplier $\kappa(v)$ for $t\mapsto vt$. For any other lift $q$ above $z$, `pinnedRoot_two_lifts` shows that the value at $q$ times $e(q)e(p)$ equals the value at $p$. This follows by evaluating a genuine function on the section and using $e(q)^2=1$.

For `IsChi` and the restriction equation in `Chi`, `pinnedRoot_comparison` proves that multiplying the root factor at $p$ by $e(p)$ recovers `pinnedClassical` at $z$ for **any** choice of $a$-datum $2\eta s'$, $s'\in F^\times$. The Whittaker factor `whittakerRoot` includes $L^{-1}$. For $L^2=\kappa(-1)$, `whittakerRoot_mul_rootFactor` includes the discriminant and gives $\kappa(t)$ times the genuine extension of the ordinary matrix factor, without any character choice. These are formulas on the root cover with explicit signs. The identification with the natural endoscopic cover and the interpretation of the signs by the corresponding cohomological pairings are separate comparisons.
