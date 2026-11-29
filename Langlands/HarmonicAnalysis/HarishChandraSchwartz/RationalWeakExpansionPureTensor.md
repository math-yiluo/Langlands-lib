# The regular weak expansion on pure tensors

Waldspurger's proof of Proposition V.1.1 computes the coefficient of a pure induced tensor
using its two unitary Jacquet projections. The comparison uses the formula on the lower Levi at
the translating elements `(1, 1)`. See *La formule de Plancherel pour les groupes p-adiques,
d’après Harish-Chandra*, printed pp. 289–292.

`UnweightedRegularPureTensorIdentityStatement` takes a Borel Haar quotient for square
integrability, the special compact and common source normalization of
`UnweightedRegularPointIdentityStatement`, a regular unitary unramified twist, and regular
unweighted continuations `C s` there. For an adapted compact-open normal basis and a stable
Casselman pairing `b`, `weakCasselmanTensorValue` pairs the unitary ordinary Jacquet
projection of `v`, translated by the Levi element `m` in the normalized action, with the
unitary opposite Jacquet projection of the smooth dual vector `ℓ`. The statement equates
this value with the sum of the lower Haar-normalized coefficients at `m` obtained by applying
`(C s).value` to the fixed compact picture of `v ⊗ ℓ`.

`unweightedRegularPointIdentity_of_pureTensors` derives the regular-point orbit identity from
that pure-tensor formula. It chooses a compact-open normal basis adapted to the given split
component and obtains a stable Casselman pairing for the admissible literal twist. The pairing
coefficient and the sum of lower coefficients are linear on the induced coefficient tensor.
`TensorProduct.ext'` extends the identity on pure tensors to all tensors. The orbit Casselman
formula and the equivalence with the fixed upper compact picture then give the result for the
section at the specified twist.
