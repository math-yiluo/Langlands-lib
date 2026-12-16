# The differential on the cuspidal inducing line

Write $\mu$ for the restriction of the character datum's weight to the
Cartan of the zero Levi via the inclusion in a cuspidal presentation. An
element of the pullback Lie algebra is written $(Y,X)$, with $Y$ in the
theta-stable parabolic of the zero Levi and $X$ in the complexified real
parabolic. Let $H$ be the projection of $Y$ to the Cartan, defined by the
Levi projection and the range identification of the presentation. Then the
linear form `inputWeight` has value
\[
    (\mu + \rho_{\mathfrak u})(H) + \operatorname{normalizedShift}(\nu)(X).
\]
Here $\rho_{\mathfrak u}$ is `rhoParabolic` for the restricted weight.

The prescribed line action before twisting is $\mu-\rho_{\mathfrak u}$.
By `HasRootGeometry.trace_projection`, the determinant twist contributes
$2\rho_{\mathfrak u}$. Applying the coordinate of the line and adding these
terms proves `standardInput_lie`. The normalized pullback adds the second
summand in the formula, giving `cuspidalInput_lie` and its coordinate version
`inputEquiv_lie`.

On the section only the first term survives. It kills the theta-stable
nilradical by the definition of the projection. On the kernel only the
second term survives. Its values on the real split and nilradical generators
are respectively $\nu+\rho$ and zero by the real parabolic projection
formulas. This computes the infinitesimal action of the line used in the
derived presentation of cuspidal induction.
