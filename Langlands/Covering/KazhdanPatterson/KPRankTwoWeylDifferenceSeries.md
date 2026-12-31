# Four radii and the crossed terms

In the notation of `KPRankTwoWeylDifferenceStatement` write $u=E_s(t)$, $v=E_{-s}(t)$, $x=E_R(t)$ and $y=E_{-R}(t)$. Thus $uv=xy=1$. Let $P_R=R a+b+x c-y d$. The theorem `WeylDifference.crossed` obtains absolute integrability summed over the lines for each crossed coefficient multiplied by `weight`, the square of the normalized discriminant.

The second difference of $P_R$ with step $s$ is
$$
 L=x(u-1)^2 c-y(v-1)^2 d.
$$
This eliminates both affine terms. Write $M$ for the second difference starting at $R+s$. For sufficiently large $R$, all four required diagonals are absolutely integrable in the sense of `SeriesIntegrable`. Thus $L$ and $M$ are too. The identities in `isolate` give
$$
 (u-v)(1+v)^2 y(M-vL)=(u-v)^4 c,\qquad
 (u-v)(1+u)^2 x(M-uL)=(u-v)^4 d.
$$
They follow from $(1+v)(u-1)=u-v$ and $(1+u)(v-1)=v-u$. The multipliers on the left have uniform bounds by the unit norms of the phases. The support hypothesis identifies the factors on the right with `weight` wherever needed. These identities also hold when the phases coincide, with no division by their difference.

`weight_series` uses the polynomial expansion of the weight as a combination of three word multipliers. The integral bounds for these words come from `SeriesIntegrable.word_mul`.
