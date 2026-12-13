# The Gauss series and the completed diagonal coefficient

`gaussDiagonalWhittaker` evaluates the Whittaker coefficient of the Eisenstein
series of a flat section at the rational lift of \(\operatorname{diag}(x,1)\).
Here \(x\) is the nonzero field element represented by the Gauss argument.

`exists_gaussDiagonalWhittaker_comparison` assumes the rank-two Whittaker
product formula, the inducing data for the Gauss series, continued complex
families and the completed L-function \(\Lambda\) of the root character.
It constructs a compact-finite section and entire functions \(H,M\) with
\(M(0)\ne 0\). For \(d=\nu_0-\nu_1\), throughout the dominant chamber
where \(\Lambda\) is analytic at \(1+nd\), it proves
\[
  H(\nu)\Lambda(1+nd) W_{x}(\nu) = M(\nu) G(d).
\]
Here \(G\) is the norm-twisted Gauss series with the inverse of the
coefficient character used for the genuine tensor. This is the comparison
underlying the continuation argument of Kazhdan and Patterson,
*Metaplectic forms*, §II.3, p. 134.

The proof chooses self-dual finite measures and takes the rational torus
sum of the test tensor. Compact finiteness follows from the complex vectors.
The product formula writes \(W_x\) as a nonzero constant times the Jacquet
sum. Dominance implies \(\sigma+\operatorname{Re}d>3/2\), allowing the
continued-factor comparison with \(G\). The Euler normalizer identifies
\(H(\nu)\Lambda(1+nd)\) with the reciprocal of the shifted inverse Euler
product in that comparison. Thus \(M\) is the product of the constant from
the product formula, the finite expansion constant and the continued
complex factors. The positive integer-ring masses and nonvanishing of the
complex factors at the initial exponents give the desired nonvanishing.
