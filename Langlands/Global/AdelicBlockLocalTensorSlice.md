# Local tensor slices of realized adelic block sections

Fix a block shape, a family of operator realizations, and a finite place $v$.
`exists_parabolic_compact_local` writes an adele as $p k \iota_v(x)$,
where $p$ is parabolic, $k$ belongs to the standard compact subgroup and
$k_v=1$. The proof removes the $v$-component from the compact factor of
an Iwasawa decomposition by multiplying by the inverse of its local insertion.

For a realized scalar section $\varphi$, `localTensorSlice` takes the normalized
Levi slice at $k$ of the right translate by $\iota_v(x)$ and inverts
`coefficientEquiv` from `AdelicBlockCoefficientTensor`. The result belongs to
the algebraic tensor product of the spaces of the given realizations.
`parabolicTensorEvaluation_localTensorSlice` recovers $\varphi(p k \iota_v(x))$
by evaluation at the Levi projection of $p$ and multiplication by the global
half modulus. Right symmetries of the scalar section at $v$ pass to the tensor
slice by injectivity of coefficient evaluation (`localTensorSlice_mul`).

`localTensorSlice_covariant` gives the normalized parabolic transformation
law at $v$ when $k_v=1$. Local insertions commute with $k$, so
`normalizedSlice_rightTranslate` applies with the same compact argument.
The Levi projection of the inserted parabolic element gives the inserted
local Levi action on coefficients, and `finiteHalfCharacter_local` gives
its local half modulus. Injectivity then gives the identity of tensors.
These are consequences of scalar section covariance and finite translation
and require no irreducibility assumptions on the local actions.
