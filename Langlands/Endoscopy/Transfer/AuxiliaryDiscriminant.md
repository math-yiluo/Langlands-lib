# The discriminant of an auxiliary lift

The archimedean matching equation uses `Transfer.Archimedean.targetRoot`
on the auxiliary group $J$. The stable orbital integral in
`GeometricTransfer.ArchIntegrals` uses the discriminant on the endoscopic
group $H$ after projection. `AuxiliaryDiscriminantStatement` compares these
conventions. Its first two assertions allow twists as in `SimultaneousTransfer.Auxiliary`.

1. Over a field of characteristic zero let $\pi:J\to H$ be the auxiliary
   extension and $p,q$ strongly regular, geometrically twisted conjugate
   points of $J$. The moving determinant at $\pi(q)$ on $H$ equals that at
   $p$ on $J$. Here the moving determinant is the determinant of one minus
   the twisted adjoint operator on the quotient by its fixed space. The
   comparison rests on conjugacy over the algebraic closure and the fact
   that the central kernel contributes only fixed directions.
2. For an archimedean field the equality gives
   `GeometricTransfer.ArchIntegrals.SameRoots` for any family of stable
   representatives and any norm data. The positive square root after
   projection is the same for every summand of the stable row.
3. For ordinary actions on $G$ and $H$, assume
   `Ordinary.OrdinaryDiscriminantStatement` and the two torus presentations
   in that statement. Then the quotient of `sourceRoot` by `targetRoot`
   is the Langlands–Shelstad factor IV of §3.6 computed with the norm,
   raised to $[F:\mathbb R]$. This exponent converts the norm to the local
   modulus used by `Archimedean.absF`. It is one over $\mathbb R$ and two
   over $\mathbb C$. The norm chart contributes no moving torus factor
   for the identity twist.

The first comparison is algebraic. It does not require choices of orbital
measures, existence of transfer, or a fundamental lemma.
