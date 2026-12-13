# Local meromorphic comparison via the scaled Whittaker coefficient

`GaussAnalyticInputs` collects the compact-finite Eisenstein continuation,
exceptional residue and Whittaker continuation properties and the rank-two
Whittaker product formula for one cover and coefficient character. Only
existence of a measure for the first property is needed. The comparison
uses the chamber formula and meromorphy of the Eisenstein series.

`gaussScaledCharacter` is \(z\mapsto\psi(xz)\) with \(x\in K^\times\).
It is continuous, trivial on the rational diagonal and nontrivial, since
multiplication by \(x\) is invertible. `GaussWhittakerScaling` states the
change of character identity for rationally invariant functions on the
cover, relating evaluation at the identity to evaluation at the rational
lift of \(\operatorname{diag}(x,1)\).

`hasLocalComparison_of_gaussAnalyticInputs` assumes both properties, the
inducing data and continued complex families. It derives the local
meromorphic comparison for the norm-twisted Gauss series with the inverse
coefficient character. This implements the use of Theorem II.2.3 in
Kazhdan and Patterson, *Metaplectic forms*, §II.3, p. 134.

The proof chooses a completed L-function of the root character and the
compact-finite section of the diagonal comparison. In the dominant chamber
the continued series agrees with the Eisenstein series of the flat section.
The latter section belongs to the twisted inducing space, so its Eisenstein
series is rationally invariant. Scaling gives precisely the coefficient at
the identity required for the compact-finite Whittaker comparison. For an
exceptional inducing character the residue property supplies a residue
on the same section space for the single positive root.
