# Differential of coinduction from the compact model

`CompactExtension.moduleRep R τ` coinduces a compact type of the connected model to a module of the full compact pair. It uses Mathlib's functions satisfying $f(sk)=\tau(s)f(k)$ for $s\in K^0$ and right translation by $K$. Here $\tau(s)$ means the action through `modelCompact`. The function space is finite-dimensional by `finite_model`, since the open identity component of a compact group has finite index.

The Lie algebra action is

$$
(D(X)f)(k)=d\tau(\operatorname{Ad}(k)X) f(k),
$$

where `modelPairLie` identifies the compact Lie algebra with its realization in the model. The identification respects the adjoint action of the component by the conjugation formula on real vectors and extension of scalars. This proves the covariance needed for $D(X)f$ to belong to the function space. The Lie bracket identity holds pointwise.

`lift_model_tangent` replaces a compact tangent curve near zero by a curve in the identity component. Openness allows this replacement, and the two curves have the same derivative in the ambient associative algebra. The real derivative is compact by skewness, so the model tangent vector is the image under `modelPairLie`.

For a curve $\gamma$ through the identity with tangent $X$, apply this lifting to $k\gamma k^{-1}$. Covariance reduces the derivative of $f(k\gamma(t))$ tested by a linear functional to the model derivative at $\operatorname{Ad}(k)X$. The dual induction principle from `VoganCompactExtension` gives the derivative identity for all functionals. The same module supplies continuity of coefficients, and the adjoint identity for right translation follows by multiplication in $K$. These constructions are internal to the compact bottom argument for groups with possibly disconnected maximal compact subgroup.
