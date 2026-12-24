# Rational split orbital integrals as Abel transforms

For an ordered pair of distinct elements $a,b$ of $F^\times$, let
$r=a/(a-b)$. Write $U(x)$ for the upper unipotent matrix with upper right
entry $x$ and $d=\operatorname{diag}(a,b)$. The map `splitAbelOrbit` sends
$(x,k)$ to the left diagonal coset of $U(rx)k$ in the determinant norm-one
group. This choice of coordinate comes from the matrix identity
$$U(rx)^{-1}dU(rx)=dU(x),$$
proved by evaluating the four entries in `splitShear_conjugate`.

Multiplication by the principal idele $r$ preserves additive adelic Haar
measure by the product formula. Consequently the image of the product of
additive and compact Haar measures under this map is independent of the
pair. By `splitOrbital_eq_map` it gives the orbital measure up to one
positive factor $c$ fixed by the measure choices.

For a compactly supported continuous test $u$ and a continuous complex
weight $w$ on the quotient, `splitOrbital_eq_abel` thus computes the weighted
integral as $c$ times the Abel transform at $d$ with weight
$(x,k)\mapsto w([U(rx)k])$. This follows by integrating against the image
measure and substituting the matrix identity. In `splitOrbitIntegral_eq_abel`
the weight is one, so the same transform applies to all regular split pairs.
These formulas are derived from the quotient coordinates in
`KPJointSplitMeasure` and the transform in `KPJointSplitAbel`.
