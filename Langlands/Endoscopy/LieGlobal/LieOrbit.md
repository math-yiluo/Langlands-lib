# Unfolding by rational conjugacy

`LieOrbitStatement` concerns an affine group $G$ locally of finite type
over a number field $k$. Put $H=G(\mathbb A_k)^1$, with its Haar measure,
and write $\Gamma$ for the principal image of $G(k)$ in $H$.
For $X\in\mathfrak g(k)$ let $\Gamma_X$ be `principalLieStabilizer X`,
the image of the rational adjoint stabilizer. `lieOrbitMeasure X` uses
the same ambient Haar measure and counting measure on $\Gamma_X$.

Suppose $f$ is a Schwartz–Bruhat test in Lie coordinates, and
$$
g \longmapsto \sum_{X\in\mathfrak g(k)} |f(\operatorname{Ad}(g^{-1})X)|
$$
is integrable on $\Gamma\backslash H$. Choose a class map
$\pi:\mathfrak g(k)\to B$ and representatives $r:B\to\mathfrak g(k)$
such that $\pi^{-1}(b)=\operatorname{Ad}(G(k))r(b)$ for every $b$.
Each integral on the right below is absolutely convergent, and
$$
\int_{\Gamma\backslash H}\sum_{X\in\mathfrak g(k)}
 f(\operatorname{Ad}(g^{-1})X)\,dg
=
\sum_{b\in B}\int_{\Gamma_{r(b)}\backslash H}
 f(\operatorname{Ad}(g^{-1})r(b))\,dg.
$$
The conclusion uses `HasSum`, so it also gives summability over the
rational classes.

This is the rational orbit step in the decomposition of Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §10.9, pp. 223–224.
The further passage to adelic stabilizers and stable classes calls for
additional measure and arithmetic arguments.
