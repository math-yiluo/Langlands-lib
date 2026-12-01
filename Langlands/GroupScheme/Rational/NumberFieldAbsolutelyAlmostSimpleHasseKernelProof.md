# The number-field Hasse kernel for absolutely almost-simple simply connected groups

`Langlands.GroupScheme.numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel`
proves `NumberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernelStatement.{u}` of
[SimplyConnectedHasseAbsolute](SimplyConnectedHasseAbsolute.md) for every universe `u`.

Let \(F\) be a number field and \(G\) a simply connected, absolutely almost-simple group
scheme over \(F\). For every finite Galois extension \(L/F\), a cocycle of \(G\) on the
cover \(\operatorname{Spec} L \to \operatorname{Spec} F\) is trivial if its pullback to the
full base-changed cover over every completion \(F_v\) is trivial, the archimedean places
included. The fields and schemes lie in the arbitrary universe `u`.

## Source

This is the trivial-kernel form of the Hasse principle for simply connected groups. In
V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (Academic Press, 1994),
§6.1, printed pp. 285–286, the Hasse principle is the injectivity of
\(H^1(F, G) \to \prod_v H^1(F_v, G)\) for simply connected \(G\). Theorem 6.6 there
(printed p. 286) gives the stronger bijectivity onto the product over the archimedean
places. §§6.7–6.8 present the arguments for the classical and the exceptional types. The
Lean statement concerns cocycles on finite Galois field covers.

In type \(E_7\) the printed deduction (§6.8, printed p. 386) applies Theorem 6.6 to the
subgroup of type \(A_7\) constructed on printed p. 377. That subgroup is not simply
connected, so the printed step is incomplete as written. Over the quadratic splitting field
\(L\) it becomes isomorphic to \(\mathrm{SL}_8/\mu_2\): the \(A_7\) coroot lattice has index
two in the cocharacter lattice of its maximal torus. Over the base field it is a nonsplit
form, since the generator of \(\operatorname{Gal}(L/F)\) acts as \(-1\) on the characters of
that torus. The note `notes/errata/platonov-rapinchuk-1994-e7-a7-subgroup.md` gives the
lattice computation over an algebraically closed field. The Library's type \(E_7\) kernel
does not use that subgroup (see below).

## Proof

The theorem applies `numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel_of_types`
of [NumberFieldHasseKernelTypeReduction](NumberFieldHasseKernelTypeReduction.md) to nine
published theorems. That reduction obtains Tits index data for \(G\) and runs through the
absolute Cartan types. It proves the types \(C\) (with \(B_2\) renumbered as \(C_2\)) and
\(G_2\) itself from the Library's type \(C\) and \(G_2\) kernels. The other types use the
following inputs.

| Case | Theorem | Module |
| --- | --- | --- |
| inner type \(A\) (reduced-norm principle) | `Langlands.CentralSimple.numberFieldReducedNormLocality` | [NumberFieldReducedNormLocalityProof](../../Algebra/NumberFieldReducedNormLocalityProof.md) |
| outer type \(A\) | `numberFieldOuterTypeAHasse` | [NumberFieldOuterTypeAHasseProof](NumberFieldOuterTypeAHasseProof.md) |
| type \(B_n\), \(n \ge 3\) | `numberFieldTypeBSimplyConnectedGaloisHasseKernel` | [NumberFieldTypeBHasseProof](NumberFieldTypeBHasseProof.md) |
| type \(D_n\), \(n \ge 5\), and type \(D_4\) with a leaf fixed by the star action | `numberFieldQuaternionicSpinHasse` | [NumberFieldQuaternionicSpinHasse](NumberFieldQuaternionicSpinHasse.md) |
| trialitarian \(D_4\) | `numberFieldTrialitarianTypeDHasse` | [NumberFieldTrialitarianHasseProof](NumberFieldTrialitarianHasseProof.md) |
| type \(E_6\) | see below | |
| type \(E_7\) | `numberFieldTypeE7Hasse` | [NumberFieldTypeE7HasseProof](NumberFieldTypeE7HasseProof.md) |
| type \(E_8\) | `numberFieldTypeE8Hasse` | [NumberFieldTypeE8HasseProof](NumberFieldTypeE8HasseProof.md) |
| type \(F_4\) | `numberFieldTypeF4Hasse` | [NumberFieldTypeF4HasseProof](NumberFieldTypeF4HasseProof.md) |

The type \(E_6\) kernel is the term
`numberFieldTypeE6Hasse_of_totallyComplex_quadratic numberFieldTotallyComplexTypeE6Vanishing
numberFieldTypeE6QuadraticHasse`. The reduction theorem of
[NumberFieldTypeE6HasseReduction](NumberFieldTypeE6HasseReduction.md) takes two inputs.
The first is the vanishing of every cocycle over a totally complex number field, from
[NumberFieldTotallyComplexTypeE6VanishingProof](NumberFieldTotallyComplexTypeE6VanishingProof.md).
The second is the Hasse kernel on a totally complex quadratic cover, from
[NumberFieldTypeE6QuadraticHasseProof](NumberFieldTypeE6QuadraticHasseProof.md). Over a
field with a real place, the reduction adjoins a square root of \(-1\) and uses
inflation–restriction to that quadratic cover.

The type \(E_7\) kernel `numberFieldTypeE7Hasse` reduces, by inflation–restriction, to a
totally complex quadratic cover over which \(G\) is quasi-split. On that cover its input
`numberFieldTypeE7QuadraticHasse` reduces a locally trivial cocycle to a cocycle of an
anisotropic maximal torus split by the quadratic extension. It then applies the anisotropic
quadratic toral kernel `numberFieldQuadraticAnisotropicToralKernel`
([NumberFieldQuadraticAnisotropicToralKernelProof](NumberFieldQuadraticAnisotropicToralKernelProof.md)),
which is proved through the rank-one subgroups attached to the simple coroots. The
\(A_7\) subgroup of the printed argument does not occur.

The proof depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
