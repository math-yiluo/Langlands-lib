# The intrinsic modulus direction has zero outer split restriction

## Statement

Let \(F\) be a number field and \(G\) an affine group scheme, locally of
finite type over \(F\), with a standard parabolic family `fam`
(`StandardParabolicFamily`). Such a family makes \(G\) connected
reductive and fixes a maximal split torus with a generic cocharacter.
For each standard index \(J\) it fixes the standard parabolic \(P_J\), its
Levi \(M_J\), its unipotent radical and its split component \(A_J\). Let \(I\le J\) be standard indices, so
\(P_I\subseteq P_J\), with proof `h`. Let `t : NestedLeviParabolic fam I J` be a
nested datum: the inclusion \(P_I\to P_J\), a projection \(P_J\to M_J\) with
section the Levi inclusion, and a parabolic of \(M_J\) corresponding to
\(P_I\). Its intrinsic presentation `t.intrinsicPresentation h` keeps the outer
maps. Its inner parabolic \(P'\) is the standard parabolic of the intrinsic
standard family of \(M_J\), with closed embedding \(P'\to M_J\). It
supplies the map \(P'\to P_I\) (`ambientParabolicHom`) and the projection
\(P_I\to P'\) (`innerParabolicProjection`).

`RelativeEisensteinModulusCentralRestrictionStatement` says: for every real
character parameter \(v\in \mathbb R\otimes X^*(P_I)\) whose pullback to
\(P'\) is the modulus parameter
\(2\rho_{P'}=1\otimes\det(\mathrm{Ad}\mid\operatorname{Lie}P')\)
(`parabolicModulusRealParameter`), the imaginary parameter \(iv\) restricts
to zero on \(A_J\). In Lean,
`fam.nestedSplitParameter h (imaginaryParameter F (fam.P I) v) = 0`. Here
`nestedSplitParameter` restricts a complex parameter of \(P_I\) along
\(A_J\to A_I\to M_I\to P_I\) and identifies the result with a parameter of
\(P_J\).

Since `nestedSplitParameter` is \(\mathbb C\)-linear, adding a real multiple
of \(iv\) to a complex parameter of \(P_I\) does not change its nested split
parameter. The file states only the vanishing.

The theorem `relativeEisensteinModulusCentralRestriction` proves the
statement.

## Proof

1. Let \(k\) be the composite
   \(A_J\to A_I\to M_I\to P_I\to P'\) of the nested split-component
   map, the Levi inclusion and `innerParabolicProjection`. The family identity
   `nestedSplitComponentHom_parabolic_comp`, the identification of the
   presentation's inclusion with `nestedParabolicHom`, and
   `innerParabolicProjection_comp` together with `section_projection` show that
   \(k\) followed by \(P'\to M_J\) is the split-component inclusion
   \(A_J\to M_J\).
2. \(A_J\) is central in \(M_J\), and \(P'\to M_J\) is a monomorphism
   because \(P'\) is a closed subgroup. By
   `CoverPreimage.isCentral_of_comp_mono`, \(k\) is central in \(P'\). By
   `Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral`,
   \(\det(\mathrm{Ad}\mid\operatorname{Lie}P')\) restricts to zero along
   \(k\).
3. Let \(\mu=i\,2\rho_{P'}\). The parameters \(iv\) and the pullback of
   \(\mu\) along `innerParabolicProjection` have the same image under the
   linear equivalence `intrinsicNestedParameterEquiv`. This uses
   `parameterRestrict_intrinsicPresentation`,
   `ambientParabolicHom_imaginaryParameter`, the hypothesis on \(v\), and
   `ambientParabolicHom_comp_innerParabolicProjection`, which says that the
   projection retracts the map \(P'\to P_I\). So the two parameters are
   equal.
4. Restriction of parameters is functorial. So the nested split parameter
   of \(iv\) is the restriction of \(\mu\) along \(k\). By
   `AdelicGroupPoints.imaginaryParameter_pullback`, this restriction is
   \(i\otimes\) the restriction of the adjoint determinant along \(k\),
   which is zero by step 2.

## Role and provenance

The vanishing part of Lapid's Proposition 5 on Levi subgroups
(E. Lapid, *On the asymptotics of the inner product of truncated
Eisenstein series*, printed pp. 323–324) varies the parameters of the
Eisenstein series. This lemma is an internal input to a derived proof of
that vanishing, which uses operators from the centre of the universal
enveloping algebra. Lapid argues with invariant pairings instead
(compare Jacquet–Lapid–Rogawski, *Periods of automorphic forms*, §12,
pp. 207–208). The lemma lets the first parameter move along the intrinsic
modulus direction without changing its restriction to the outer split
component. `relativeEisensteinModulusDirection` in the module
`Langlands.Global.AdelicRelativeEisensteinModulusDirection` supplies such
a lift \(v\) of \(2\rho_{P'}\).
