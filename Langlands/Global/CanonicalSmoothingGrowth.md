# Uniform moderate growth of canonical automorphic smoothings

For a connected reductive group over a number field let $v$ belong to
$L^2(A_G G(F)\backslash G(\mathbb A))$. A smooth compactly supported adelic
kernel $k$ determines the function
$$
  F_{k,v}(x)=\int_{G(\mathbb A)} k(a)v(xa)\,da.
$$
`canonicalSmoothRational` places this function in the space of finite-level
smooth rationally invariant functions. It uses the pointwise representative
`canonicalL2Smoothing`, its smoothness and its invariance under $A_G G(F)$.

For a closed matrix embedding of positive size,
`exists_uniform_canonicalL2Smoothing_bound` chooses a natural exponent $m$
before any compactly supported continuous kernel or vector. For the scaled
adelic height $H$ it proves
$$
 |F_{k,v}(x)| \le C_k H(x)^m \|v\|_2.
$$
The proof refines the quantifier order of the estimate in
`AdelicCanonicalL2Smoothing`. It first takes the exponent from
`canonicalSubgroupConjugateGrowth` and only then uses the conjugation bound
for the compact set formed by products of points of the kernel support with
inverses of such points. The convolution kernel estimate and Cauchy–Schwarz
give the displayed bound since $H \ge 1$.

`canonicalSmoothRational_derivative` passes to each archimedean slice and
uses `adelicRightConvolutionEnveloping` to move an arbitrary enveloping
operator onto the kernel. The resulting test is supported in the original
topological support and is independent of $v$. Applying the uniform estimate
and converting the scaled height bound to the source norm proves
`canonicalSmoothRational_uniformGrowth`. The constants may depend on the
operator. The common exponent is what the rapid decay theorem for truncation
requires.
