# Jacquet cuts of determinant twists of centered Steinberg

`cyclicJacquetSteinbergTwist` computes the normalized Jacquet tensor of a centered Steinberg representation twisted by \(\chi\circ\det\). Each block inherits \(\chi\circ\det\) on its own general linear group, together with the cut exponent from `cyclicJacquetSteinbergCuts`. In the cyclic induction of Waldspurger III.5, the characters \(\chi\) are the successive unramified phases of the inducing rows. [Waldspurger, *Intégrales orbitales tordues sur \(\mathrm{GL}(N)\) et corps locaux*, Canadian Journal of Mathematics 43 (4) (1991), pp. 861–862](https://doi.org/10.4153/CJM-1991-049-5)

The determinant character is trivial on the upper radical. The normalized Jacquet twist equivalence therefore restricts it to the embedded block Levi. On pure tensors, the determinant of a block diagonal matrix is the product of the block determinants, and multilinearity absorbs the corresponding scalars in the individual factors.
