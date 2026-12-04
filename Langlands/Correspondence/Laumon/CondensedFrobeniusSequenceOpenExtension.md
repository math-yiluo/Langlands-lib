# The Frobenius sequence and open extension by zero

`Langlands.Henniart.Laumon.condensedFrobeniusSequenceOpenExtension` proves
[CondensedFrobeniusSequenceOpenExtensionStatement](CondensedGeometricFiberFrobeniusSequenceInputs.md).
Let \(j\colon U\to X\) be the inclusion of an open subscheme of a separated
finite-type scheme over the finite field, and let \(i\colon Z\to X\) be its
closed complement. If a constructible condensed \(\overline{\mathbf Q}_{\ell}\)-module
object \(N\) on \(U\) satisfies the Frobenius property for \(U\), the theorem
gives the property for \(M=j_!N\) on \(X\).

Write \(p\colon \bar X\to X\) for the geometric-fibre projection. It is
integral by base change of the algebraic closure of the finite field. The
geometric fibre is noetherian by finite type over that algebraic closure.
Extension by zero and pullback preserve constructibility. Apply
[integral derived base change](../../AlgebraicGeometry/CondensedIntegralBaseChange.md)
to \((p^*M)[0]\) for \(j\) and for \(i\). Taking cohomology gives the
[classical right derived comparisons](../../AlgebraicGeometry/CondensedRightDerivedBaseChange.md)
in every nonnegative degree, with the pullback comparison around each
geometric-fibre square.

On \(U\), the adjunction unit identifies \(j^*M\) with \(N\), so the assumed
acyclicity gives vanishing of the positive-degree images after \(j^*\).
On \(Z\), disjointness gives \(i^*M=0\), so the same comparisons give
vanishing after \(i^*\) in every degree including zero. Since \(j^*\) and
\(i^*\) jointly reflect zero, the images in positive degree vanish on \(X\).

Weakly étale base change identifies the restriction of the Frobenius complex
to \(U\) with the complex for \(j^* M\), by the unit and automorphism
comparison in [CondensedFrobeniusSequenceLocal](CondensedFrobeniusSequenceLocal.md).
Its restriction to \(Z\) has all terms zero by the degree-zero vanishing.
Both pullbacks are exact. Apply joint reflection of zero to the homology of
the complex, the kernel of its first map, and the cokernel of its second map
to obtain exactness, monicity and epicity. These give the invariants-unit
isomorphism and epicity of the difference required by the Frobenius property.

The open and closed restriction facts are from
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.OpenClosed` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The proof combines them with the
comparison of Frobenius complexes using the canonical structure on \(p^*M\).
