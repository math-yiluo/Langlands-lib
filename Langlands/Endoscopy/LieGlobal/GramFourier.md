# The self-dual measure in p-adic Gram coordinates

`Langlands.Endoscopy.LieGlobal.GramFourierStatement` states the following
local calculation. Let $F$ be a p-adic field with any of its specified
local field topologies. Let $\psi$ be a nontrivial continuous unitary
additive character and $\nu$ a self-dual scalar Haar measure for $\psi$.
For a symmetric invertible $n$ by $n$ matrix $B$, the measure self-dual
for $(x,y)\mapsto\psi(xBy^t)$ on rows is
$$
  |\det B|_F^{1/2}\,\nu^{\otimes n}.
$$
Here $|\cdot|_F$ uses the residue cardinality. The positive-sign transform
at $x$ equals $|\det B|_F^{1/2}$ times the ordinary row transform at $xB$.
This last equality of Lean integrals holds for any function, using the
Bochner integral convention outside the integrable case. It implies no
integrability assertion for arbitrary functions.

This is a derived coordinate formula for the self-dual Lie algebra measure
in Waldspurger, *Le lemme fondamental implique le transfert* (1997), p. 154,
and the localization of the rational pairing in §10.5, p. 216. Applying the
row transform twice with the substitution $x\mapsto xB$ contributes the
reciprocal determinant modulus by `rowFourierIntegral_vecMul`. The two
square roots compensate for this Jacobian. In adelic applications these
local multipliers enter the number field product formula for $\det B$.
