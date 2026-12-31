# Compact averages of truncated convolutions

`KPTruncationCompactAverageStatement` concerns a connected reductive group $G$ over a number field $F$ with the affine, smooth and finite type hypotheses in the statement. Fix the maximal split torus, generic cocharacter, relative root reflection data, minimal Iwasawa compact $K$ and restriction isomorphism used by `ArthurTruncation.truncation`. Let $L$ be a compact subgroup of the infinite adelic group with image in $K$. Write $j$ for its inclusion and use a finite left invariant Borel measure $m$ on $L$.

For a continuous weight $w$ and an adelic test $u$, put
$$
 a(g)=\int_L w(k)u(j(k)^{-1}g)\,dm(k).
$$
Then $a$ is an adelic test. If the left translates of $w$ span a finite-dimensional complex space, $a$ satisfies `IsLeftFiniteTestFunction` for $L$.

For a continuous left $G(F)$-invariant function $f$ on the adelic group, write $R(u)f$ for right convolution and $\Lambda^T$ for Arthur truncation at any parameter $T$. For each adelic $x$ the function $k\mapsto (\Lambda^T R(u)f)(xj(k))$ is continuous and
$$
 (\Lambda^T R(a)f)(x)=\int_L w(k)(\Lambda^T R(u)f)(xj(k))\,dm(k).
$$

This is an internal compatibility result for applying the left-finite Maass–Selberg formula to compact averages in rank two. The averaging convention is that of `AdelicCompactKernelAverage`. The finite sum argument in `AdelicWavePacketTruncationIntegral` suggests integrating over $L$ because right multiplication by $j(k)$ preserves the Iwasawa height and hence all the cutoff factors.
