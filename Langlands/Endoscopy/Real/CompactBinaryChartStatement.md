# The real circle chart for the nonsplit binary group

The compact torus in dimension two gives an elementary case of the real character problem of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). This internal calculation uses the form and reflection of `EvenOrthogonal`, the real matrix topology in `RealOuterPacketStatement`, and the norm convention of `RealEllipticCharacterStatement`.

## The chart

Let $d$ be a nonzero real number and $r$ a real square root of $-d$. For $v=(x,y)$ let $c_r(v)=x+iry$. Write $G$ for the special orthogonal group of $2(x^2-dy^2)$. `CompactBinaryChartStatement` asserts the existence and uniqueness of a topological group isomorphism $e:S^1\to G$ with
$$
c_r(e(t)v)=t c_r(v)
$$
for every $t$ and $v$. Both continuity and continuity of the inverse refer to the topology induced from the general linear group. The expected matrix for $t=a+ib$ is $\left(\begin{smallmatrix}a&-rb\\b/r&a\end{smallmatrix}\right)$. The sign of $r$ specifies the orientation.

## Results proved in the module

`coordinate_norm` computes the form on the diagonal as twice the squared complex norm, and `coordinate_injective` recovers both real entries by taking real and imaginary parts. The latter gives uniqueness of the chart by testing the action on every vector. Both replacing $r$ by $-r$ and acting by the designated reflection conjugate the coordinate. As conjugation inverts a circle element, `IsRotation.orientation` compares the two chart choices by inversion and `IsRotation.inversion` realizes the outer action in the chart. Compactness follows by the homeomorphism.

For a chart satisfying the formula, `IsRotation.invariant_iff` proves that a continuous character of $G$ fixed by the reflection must be trivial. The value on each rotation is its own inverse, and every rotation is a square by halving the argument. The trivial character is invariant.

For a Weil section $\phi$ with $\chi(j)=-1$ and a group isomorphism $u:\mathbb C^\times\to\widehat G$ to the dual special group, `Matches` expresses the equation
$$
\phi(z)_{\widehat G}=u\big(\xi(e(z/\bar z))\big) \qquad (z\in\mathbb C^\times).
$$
Here $z/\bar z$ denotes `normPoint`, the rank-one specialization of `ellipticNorm`. Its surjectivity gives uniqueness of a matching character by injectivity of $u$. `stable_iff_matches_one` uses `CompactBinary.stable_iff` to characterize stable sections by matching the trivial character. Thus `IsRotation.stable_iff_invariant` identifies stability with existence of a unique invariant matching character. This conclusion holds for every $u$ since the stable restriction is trivial. It makes no classification claim for the other sections.
