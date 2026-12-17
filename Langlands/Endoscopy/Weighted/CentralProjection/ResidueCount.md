# Counting the three residue groups in the central product

`ResidueCountStatement` is a finite-field calculation for comparing Haar
measures in central projection. Let $k$ be finite, let $K$ be an
algebraically closed extension and let $G,Z,H$ be affine group schemes over
$k$, with $Z$ and $H$ smooth and connected. Write $F$ for the action of
$x\mapsto x^{\#k}$ on $K$-points, given in Lean by `residueFrob`.
`ResidueIsogeny` consists of a surjective group homomorphism
$$
f:Z(K)\times H(K)\longrightarrow G(K)
$$
with finite kernel satisfying $F(f(z,h))=f(F(z),F(h))$. These are the
geometric point properties used here. In particular it suffices to have
the induced map of a central isogeny over $k$. The conclusion is
$$
\#G(k)=\#Z(k)\,\#H(k).
$$
Lean uses `Nat.card` on the groups of actual affine points. No surjectivity
on rational points is required.

## Origin and use

This is a derived step toward the measure ratio in Waldspurger §4.4. In
the hyperspecial setting take the special fibres of the ambient integral
model, the connected center and the simply connected cover of the derived
group. The product is multiplication of the two images. For surjective
reductions the counts are the indices of the first congruence subgroups.
The displayed equality is therefore the finite quotient calculation needed
when all three hyperspecial subgroups have Haar mass one. The matching of
stabilizer measures via local exponentials is a separate comparison.

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§2.4 and 4.4, pp. 124 and 144–146.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
  orbitales*, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §3.10, pp. 39–40.
