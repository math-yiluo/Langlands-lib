# The fixed dual kernel and its components

`Langlands.Stabilization.Descent.TamagawaComponentsStatement` gives an
exponential version of the identification (3) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.14,
pp. 911–913. The two nontrivial terms `D.B` and `D.C` of the continuous
complex are the multiplicatively written cocharacter lattices \(X_1,X_2\)
of \(\hat S/\hat S^{\hat\theta,0}\) and \(\hat S_{\mathrm{ad}}\).
Their differential `D.g` is the map induced by \(1-\hat\theta\).
The degree-zero group `D.H0` is the \(H^{1,0}\) of (3).

The book uses the rational spaces and their quotients by the lattices
in (4). One can use the complex logarithm spaces viewed as real vector
spaces instead. `Tamagawa.LogDiagram` records the two spaces \(U,V\),
the discrete period embeddings \(i,j\), the Galois actions \(a,b\)
and their intertwining linear map \(F\) extending the lattice map.
The acting group is compact and \(a\) is locally constant. The hypothesis
\(F(U^\Gamma)=V^\Gamma\) is the analogue of the surjectivity obtained
from (5)–(6) and ellipticity.

`L.logs` is the additive group of \(x\in U\) such that
\(a_\sigma x-x\in i(X_1)\) for all \(\sigma\) and \(Fx\in j(X_2)\).
These are the logarithms of the fixed points of the kernel \(K\) of
the torus map. In the application the character module `M` with action
`ρ` presents \(K=Z(\hat G)/(Z(\hat G)\cap\hat T^{\hat\theta,0})\).
The exponential on `L.logs` is supplied as a continuous open surjection
`p` onto `LocalDuality.fixedDual ρ`, written additively, with kernel
the first period lattice. This is the restriction of the exponential
to the full preimage of the fixed kernel.

The conclusion identifies `D.H0` with `LocalDuality.Components ρ`.
For any logarithm \(x\) representing a cocycle \((1,y,z)\), meaning
\(i(y_\sigma)=a_\sigma x-x\) and \(j(z)=Fx\), the isomorphism sends
its class to the component of \(p(x)\). This formulation assumes the
exponential presentation and the surjectivity on invariant spaces.
It does not derive the description of \(K\) from the root datum.
