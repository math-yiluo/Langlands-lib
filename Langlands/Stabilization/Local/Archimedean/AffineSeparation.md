# Separating symmetric affine coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4, printed p. 1119 after (3), assert determination by $J$. The proposition on p. 1120 uses uniqueness for rapidly decreasing coefficients. `AffineSeparationStatement` gives a sufficient approximation criterion for this latter application, with the fixed measures and character convention of `AffineSpectrum`.

A family $u$ is `Regular` here if each $u_i$ is continuous, bounded and integrable on its measured affine space $X_i$. The bounds can depend on $i$. Write `Represents` for integrability of every product $u_i\chi_i(f)$ and the identity
\[
 J(f)=\sum_i\int_{X_i}u_i(x)\chi_i(f,x)\,d\mu_i(x)
\]
with unconditional convergence. The conclusion is equality of any two regular families satisfying `Symmetric` and representing the same functional. The measures must be positive on nonempty open sets.

For $g(\tilde\sigma)=r(g,i)\tilde\sigma_g$, IX.5.6 (1), printed p. 1071, transports the whole distribution, and volume I, IV.1.2, pp. 427, 429 and IV.1.4 (2), p. 433 give linearity of the trace in the lift. Hence the character multiplier is $z(g,i)=r(g,i)^{-1}$. The two laws for the bilinear pairing are
\[
 \chi_{gi}(f,gx)=z(g,i)\chi_i(f,x),\qquad u_i(x)=z(g,i)u_{gi}(gx).
\]
The literal (3) of IX.8.4 uses $r$ in the second law. It agrees with this normalization if $r^2=1$ throughout. With arbitrary choices of lifts the separation criterion uses $r^{-1}$ in the second law and $r$ in the orbit test.

The extra hypothesis `Approximation` concerns only the test characters. Given a bounded continuous $v$ on one $X_i$, let $b$ be its extension by zero to the other indices (`single`). The reciprocal scalar in `orbit` is dual to the one in `Symmetric`. We require a sequence of tests $f_n$ with
\[
 \chi_j(f_n,x)\longrightarrow \sum_{g\in W}z(g,j)^{-1}b_{gj}(gx)
\]
almost everywhere for every $j$. The character families are uniformly bounded in $n,j,x$ and vanish off one finite set of indices, which may depend on $i,v$. This allows approximation on a collection of intersecting affine spaces without demanding exact isolation by a single character. It is an additional Paley–Wiener approximation input introduced to justify separation. IX.8.4 does not state this criterion. This result concerns the bounded integrable case and does not establish the assertion for all coefficients of polynomial growth.
