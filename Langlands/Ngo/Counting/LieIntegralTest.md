# The Lie test over a valued extension

Let $L/F$ be a valued field extension and let $M$ be an integral model of $G/F$. Write $V$ for a relative Lie vector scheme of the model and $W$ for one of its generic group. For $y\in W(L)$, `lieModelValue` uses the inverse of the generic Lie isomorphism and the base change adjunction to read $y$ as an $L$-point of $V$. The set `lieIntegralTest` consists of the points for which this value extends to $\mathcal O_L$ over $\mathcal O_F$.

`Langlands.Ngo.Counting.LieIntegralTestStatement` asserts three properties for all such data.

* The model value intertwines the adjoint actions of $G(L)$ and the model group on $L$-points under `genericPointMulEquiv`.
* The test is stable under the image in $G(L)$ of the integral subgroup of the model over $\mathcal O_L$.
* The image of $z\in W(F)$ under `fixedSection` passes the test exactly when $z$ belongs to `M.integralLiePoints V W`.

This internal comparison comes from the model definition of the Lie test in the local orbital integral. It supplies the stability and rational restriction properties used to describe a local Springer locus by cosets after extension of the valued field. It makes no assumption of discreteness or completeness of the valuations.
