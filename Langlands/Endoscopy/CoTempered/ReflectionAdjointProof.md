# Proof of the adjoint law for the normalized maximal reflection

`ReflectionAdjoint.reflectionAdjoint` proves
[ReflectionAdjointStatement](ReflectionAdjoint.md). Its main step,
`reflectionAdjointOfIntegrals`, works before there are continued values at
zero. In place of `Normalized` and `ReverseNormalized` it takes the domain,
integral and coefficient meromorphy hypotheses directly: an open preconnected
$S\ni 0$ containing the nonempty open chamber $A$, the integral formulas
$R(s)=r(s)^{-1}J(s)$ on $A$ and $R'(t)=r'(t)^{-1}J'(t)$ on $j(A)$, and
meromorphy of the forward coefficients on $S$ and of the reverse coefficients
at $j(s)$ for $s\in S$. It still needs the common punctured interval of
analyticity. It makes no assumption that the value assigned to either family
at zero agrees with a limit. Its conclusion is the same identity of `pairing`
on the punctured imaginary axis as in the statement.

## From factor unitarity to duality on a line

The degree equation $2k+n=N$ with $k>0$ gives $n<N$. Apply `UnitaryBelow`
at this inequality and `UnitaryGL` to the two factors. The product formula
for $b$ and equivariance of the carrier identification give invariance at
zero on pairs of pure tensors. Additivity in each argument, by two tensor
inductions, and surjectivity of the identification give invariance for all
vectors. Put $j(s)=-\bar s$. By `IsLine`, $\pi_s(m)=\exp(s\,a(m))\pi_0(m)$.
By conjugate linearity in the first argument and reality of $a(m)$ the two
scalar twists contribute
$$
 \overline{\exp(s a(m))}\exp(j(s)a(m))=1.
$$
Hence $b(\pi_s(m)v,\pi_{j(s)}(m)v')=b(v,v')$ for all $s$, $m$, $v$, $v'$.
This is the Hermitian duality between $\pi_s$ and $\pi_{j(s)}$ required by
`weylAdjoint`.

## The two normalizations

Fix $s\in A$. Take the raw maps $J$ at $s$ and $J'$ at $j(s)\in j(A)$
from the integral formulas. Apply [weylAdjoint](WeylAdjointProof.md) to
these maps, with the geometry data of the lift, smoothness at $s$ and
$j(s)$, and the duality just proved. It gives
$\langle Jf,g\rangle_K=\langle f,J'g\rangle_K$ for the mixed pairing `cross`
over $K$. Conjugate symmetry of `cross` (`cross_conj`) and linearity on the
right (`cross_smul_right`) move the forward multiplier outside the pairing
with a conjugation. The second assertion of
[arthurAdjoint](ArthurAdjointProof.md), applied to `AdjointScalars` at
$s\in A$, identifies that scalar with the reverse one:
$\overline{e(s)r(s)^{-1}}=r'(j(s))^{-1}$. Thus
$$
 \langle e(s)R(s)f,g\rangle_K
 =\overline{e(s)r(s)^{-1}}\langle Jf,g\rangle_K
 =r'(j(s))^{-1}\langle f,J'g\rangle_K
 =\langle f,R'(j(s))g\rangle_K.
$$
[adjointContinuation](AdjointContinuationProof.md), applied with
$\sigma_s=\pi_s$ and $\tau_s=w\pi_s$, continues this identity on $A$ to the
punctured imaginary axis, where $j(s)=s$ and the mixed pairing is `pairing`.
Its remaining inputs are the compactness, openness and Iwasawa fields of
`Geometry`, `IsInner b`, the two flat extension hypotheses, the domain and
meromorphy hypotheses above, meromorphy of $e$ on $S$, analyticity of $e$ at
zero, and the common interval of analyticity.

For the stated version with continued families, projecting the two sets of
normalization hypotheses supplies all the data for
`reflectionAdjointOfIntegrals`. The `Continued` fields of `Normalized` and
`ReverseNormalized` are not used.

## Hypotheses not used by the proof

The proof uses neither the continuity nor the additivity of $a$, nor
$e(0)\neq0$. These hypotheses stay in the statement and in
`reflectionAdjointOfIntegrals`, which keep the signature of the statement.
