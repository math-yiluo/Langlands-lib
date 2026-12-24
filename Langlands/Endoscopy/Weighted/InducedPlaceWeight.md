# Induced root systems at a decomposition subgroup

This construction combines the projection of Halleck-Dubé, Remark 16.10
(p. 153), with the root contributions in §16.4, Lemmas 16.17 and 16.22.
It allows the local action to come from any homomorphism
$f\colon\Delta\to\Gamma$. `ParameterRestriction.along` and
`InducedDatum.along` restrict the equivariance conditions along $f$.
`RootInduction.localImage` coarsens the local orbit via the inclusion
$S\subseteq M$ and the local Weyl twist. The proof of `localProjects`
uses the orbit of the same toral representative. No ellipticity assumption
on the restricted actions is used.

`InducedDatum.globalBlock_of_leviUnit` assumes the row satisfies
$R\cap M=S$. Every induced root outside the induced Levi then comes from
a root outside $M$. Unit values there give the constant family with the
prescribed mass after projection to global directions.

`InducedDatum.globalBlock_of_transverse` takes a transverse pair with
representative $i$ outside $S$. If the row omits $i$, the restricted point
has unit values outside the induced Levi. Otherwise choose its corresponding
index $j$ and use `LocalLieFamily.globalBlock_of_transverse`. The input
`rootMoment` divides the local root Levi integral by the length of the
local projected coroot. At a transverse root that length is nonzero, and
the quotient is the first moment. The required mass $m$ and first moment
$r$ are scalar hypotheses. Global ellipticity identifies the two global
coroot vectors via `InducedDatum.corootPoint_val`. Thus the segment has
value $d r\lVert v_\Gamma\rVert$ using the global projected coroot
$v_\Gamma$ of $i$. This comparison allows different local coroot lengths
in the original and induced systems.
