# Whittaker normalization and twisted coefficients

The equations for $\theta_W$ in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4, p. 18, motivate `Langlands.Endoscopy.WhittakerTwist`. For a representation $\rho$ of a group $G$ over a field, an automorphism $\theta$ and a functional $\ell$ transforming by a given subgroup character, the data consist of a linear equivalence $T$, nonvanishing of $\ell$ and the equations

$$T\rho(g)=\rho(\theta(g))T,\qquad \ell T=\ell.$$

These data concern the module carrying $\ell$, which in the source is a generic standard module. They give neither existence for such standard modules nor descent to their Langlands quotients. No irreducibility is assumed.

Write $W_v(g)=\ell(\rho(g)v)$ for the value of `Whittaker.coefficientMap`. Substitution gives $W_{Tv}(\theta g)=W_v(g)$. When the coefficient map is injective this determines $T$ by surjectivity of $\theta$, and applying the formula twice proves involutivity if $\theta^2=1$. Injectivity is an explicit extra hypothesis for these two deductions.

`twisted_coefficient` moves the final factor $\theta(x)$ across $T$ in $W_{Tv}(x^{-1}\delta\theta(x))$ to obtain $W_{T\rho(x)v}(x^{-1}\delta)$. `gl_coefficient` uses the signed conjugate inverse transpose `glTwist` from the same section of the source and `TraceFormula.twistedConj_mul` to apply this identity after successive changes by $x$ and $y$. The resulting vector is $T\rho(xy)v$. No invariance of a single coefficient under twisted conjugation is required.
