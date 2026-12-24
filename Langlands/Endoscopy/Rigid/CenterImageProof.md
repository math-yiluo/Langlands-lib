# Restriction of characters from the refined dual centre

`Langlands.Endoscopy.Rigid.centerImageStatement` proves `CenterImageStatement`
from `Langlands.Endoscopy.Rigid.RefinedCenterStatement`. For any valid
`[Z → G]` over a field `F` with separable closure `K`, restriction sends every
point of `Z(Ĝ̄)⁺` into `Z(Ĝ)^Γ` and sends its identity component into the
identity component of `Z(Ĝ)^Γ`.

## The map on character modules

Write `q : G → Ḡ` for the quotient and `p = toYbarPlusRed hX` for the
composite of `q_* : π₁(G) → π₁(Ḡ)` with the projection modulo
`augmentationImageRed hX`. The lemma `augmentationRed_le_ker_toYbarPlusRed`
shows that `p` kills the augmentation submodule of `π₁(G)`. By
`Submodule.span_le` it suffices to check the generators `σ m − m`.
The equivariance clause of `algebraicFundamentalGroupMap`, applied to `q`
with the chosen presentations of both groups, gives

\[
  q_*(\sigma m-m)=\sigma(q_*m)-q_*m.
\]

The right side is a generator of `augmentationImageRed hX`, so its class is zero.

## Fixed points and the identity component

For a character `s` of `YbarPlusRed hX`, `centerImage s` is its restriction
along `p`. Since `p(σ m) = p(m)`, evaluation of `s` gives `IsGaloisFixedCenter`.
Now suppose `s` is trivial on torsion. If `n m` belongs to `augmentationRed hX`
for some nonzero integer `n`, then `n p(m) = p(n m) = 0` by the same lemma.
Thus `n` witnesses membership of `p(m)` in `Submodule.torsion ℤ (YbarPlusRed hX)`,
so `s(p(m)) = 1`. Together with fixedness this gives `IsInFixedIdentityComponent`.

The character module and torsion criterion come from T. Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
§5.3, proof of Proposition 5.3 on p. 597. Pages 598–599 use the projection
from the refined centre to compare refined and ordinary endoscopic data
(`kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`).
