# The spectral transform of a convolution row

Let $P$ be a submodule of $L^2(Y)$ and let $U$ be a linear isometry from a
complex inner product space $W$ onto $P^\perp$. For $v\in L^2(Y)$,
`rowTransform` is the unique $w\in W$ with $Uw=\operatorname{pr}_{P^\perp}v$.
The definition chooses a preimage from the range equality. The isometry
makes this choice unique and gives continuity. Orthogonality gives

$$
  \langle w,x\rangle=\langle v,Ux\rangle\qquad(x\in W).
$$

Here the inner product is linear in its second variable. Applying the
isometry to both entries of a pairing gives `continuousDiagonal_rowTransform`
after integration over a cutoff set.

## One minimal parabolic

`exists_rowTransform` applies this construction with $P$ equal to the
discrete spectrum. Assume that its orthogonal complement equals the
parabolic spectrum of a single minimal parabolic. The theorem takes the
root presentation, unipotent radical, Levi splitting, maximal Iwasawa
compact, compatible measure, matrix embedding, differential calculus,
parameter charts and normalized weight used in `relativeSpectralTransformScale`.
It also requires a nonempty finite enumeration of the Weyl parameter maps
without repetition, their measure-preserving actions in relative coordinates,
and imaginary intertwining operators for the chosen representatives.

Write $q$ for the size of this enumeration, $d\nu$ for `spectralMeasure`
in the relative chart, and $k_f$ for the canonical row of a continuous
compactly supported test function $f$. There are a positive real $\kappa$
and continuous maps $y\mapsto R_f(y)$ into the Weyl-compatible family
space such that the continuous diagonal for $k_f,k_h$ on $D$ equals

$$
  \int_D\int \langle R_f(y)(x),R_h(y)(x)\rangle\,q^{-1}d\nu(x)\,dy .
$$

Here $dy$ is the canonical quotient measure. Both sides use Lean's total
integral convention. This equality alone gives no integrability estimate
as the cutoff varies. For a smooth compactly supported family $\Phi$ with
coefficients $c_j$ and inducing forms having the specified meromorphic
Eisenstein continuations $E_j$, the pointwise test at $y=[g]$ is

$$
 q\kappa\int\langle R_f([g])(x),\Phi(x)\rangle\,q^{-1}d\nu(x)
   = \operatorname{packetEvaluation}(e_r,f,c,E,g).
$$

The proof uses the singleton index set in `relativeSpectralTransformScale`.
Its range assertion supplies $U$. The singleton Hilbert sum reduces to
one $L^2$ pairing with measure $q^{-1}d\nu$. The transform represents
$\kappa U\Phi$ almost everywhere by $q^{-1}$ times the Eisenstein packet.
Multiplying by $q$ and using `canonicalRow_inner_packet` proves the test
formula. This argument does not compute the intertwining operators or the
cutoff asymptotic.
