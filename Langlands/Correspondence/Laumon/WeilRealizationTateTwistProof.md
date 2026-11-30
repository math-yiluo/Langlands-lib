# Weil realization of arithmetic Tate twists

`Langlands.Henniart.Laumon.weilRealizationTateTwist` proves
`Langlands.Henniart.Laumon.WeilRealizationTateTwistStatement`
(`Langlands/Correspondence/Laumon/WeilRealizationLifting.lean`). For a separated
finite-type scheme \(X\) over a finite field \(k\) and a prime
\(\ell\ne\operatorname{char}(k)\), write \(R\) for `weilRealization k ℓ X`. For every
\(d\in\mathbf Z\), the theorem gives a natural isomorphism of functors
\[
 R\bigl(-\otimes^{\mathrm L}\overline{\mathbf Q}_\ell(d)\bigr)
       \simeq R(-)(d),
\]
from the arithmetic twist `tensorRight (boundedConstructibleTateTwist ℓ X d 0)` followed
by \(R\) to \(R\) followed by `WeilComplex.tateTwist k ℓ X.left d`. The statement asks only
for the existence of such an isomorphism, and the proof gives no more.

## Nonnegative twists

Let \(d\geq 0\). The weil-conjectures theorem
`WeilSheaf.purity_nonempty_toCondensedTateDescentIso` gives an isomorphism between the
condensed image of the cyclotomic Weil sheaf `WeilSheaf.tateTwistSheaf k ℓ X.left d` and
the geometric-fibre descent (`geometricFiberWeilLowerStar`) of the arithmetic Tate sheaf
`ProEtale.tateTwist X.left ℓ d`. From this isomorphism of objects the proof builds the
natural isomorphism in three steps.

1. Tensoring with the arithmetic Tate sheaf commutes with geometric-fibre descent
   (`tensorRightCompGeometricFiberWeilLowerStarIso`,
   `Langlands/Correspondence/Laumon/GeometricFiberWeilTensor.lean`).
2. Tensoring with the Weil Tate sheaf commutes with the passage to condensed Frobenius
   pairs (`ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso`); the isomorphism of objects
   replaces the fixed tensor factor by the descended arithmetic sheaf
   (`IsoAlgebra.tensorWithIsoOfIso`).
3. The arithmetic Tate sheaf is locally free (`isLocallyFree_tateTwist`), hence flat, and
   `boundedConstructibleTateTwist ℓ X d 0` is this sheaf placed in degree zero; the Weil Tate
   sheaf is lisse (`WeilSheaf.isLisse_tateTwistSheaf`). So
   `weilRealizationLisseTensorIsoOfSheafComparison`
   (`Langlands/Correspondence/Laumon/WeilRealizationTensor.lean`) turns the two sheaf-level
   comparisons into a natural isomorphism between the derived tensor product followed by
   \(R\) and \(R\) followed by `WeilComplex.tensorLisse`, which for the Tate sheaf is
   `WeilComplex.tateTwist k ℓ X.left d`.

## Negative twists

Let \(d=-n-1\) with \(n\geq 0\), and let \(\alpha\) be a comparison for the twist by
\(n+1\). On the arithmetic side, `arithmeticNegativeTateTwistCompPositiveIso`
(`Langlands/Correspondence/Laumon/ArithmeticTateTensorInverse.lean`) identifies the
composite of the twists by \(-n-1\) and by \(n+1\) with the identity. On the Weil side,
`WeilComplex.tateTwistCompTateTwistIso` identifies the twist by \(n+1\) followed by the
twist by \(-n-1\) with the identity. The comparison for \(-n-1\) is the composite

\[
 R\circ T_{-n-1}\;\simeq\;(-n-1)\circ(n+1)\circ R\circ T_{-n-1}
 \;\xrightarrow{\ \alpha^{-1}\ }\;(-n-1)\circ R\circ T_{n+1}\circ T_{-n-1}
 \;\simeq\;(-n-1)\circ R,
\]

where \(T_m\) is the arithmetic twist by \(m\), \((m)\) is the Weil twist by \(m\), and
functors are composed from right to left. This is the general construction
`inverseComparison` of the file, applied to these three isomorphisms.

## Source

The comparison in degree \(-1\) is the Tate term of the target in Laumon's Fourier
inversion formula: G. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Théorème (1.2.2.1) and
Corollaire (1.2.2.3), pp. 141–143. That realization carries
\(\overline{\mathbf Q}_\ell(d)\) to the Weil Tate twist is the definition of the two
twists by the cyclotomic character; the Lean proof follows the constructions of the
Library and of weil-conjectures, not a proof in the literature.
