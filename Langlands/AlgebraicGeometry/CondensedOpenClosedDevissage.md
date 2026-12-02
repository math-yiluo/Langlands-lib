# Dévissage of condensed module objects along a stratification

Module `Langlands.AlgebraicGeometry.CondensedOpenClosedDevissage`, namespace
`Langlands.CondensedDevissage`.

## Setting

\(\Lambda\) is a commutative condensed ring (`Λ : Sheaf (coherentTopology Profinite) Ab` with
`[MonObj Λ] [IsCommMonObj Λ]`). For a scheme \(X\), module objects over \(\Lambda_X\) are the objects
of `Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)`, the module objects over the
pullback of \(\Lambda\) to the pro-étale site of \(X\). For an open immersion \(j\) we write
\(j_!\) for extension by zero (`(j)_!open⟦Λ⟧`), left adjoint to \(j^*\)
(`openImmersionLowerShriekUpperStarAdjunction Λ j`). For a morphism \(\kappa\), \(\kappa^*\) and
\(\kappa_*\) are `(κ)^*⟦Λ⟧` and `(κ)_*⟦Λ⟧`. These are the functors of weil-conjectures.

A *property* is an `ObjectProperty` of an abelian category. Mathlib's classes say that it is
closed under isomorphisms (`IsClosedUnderIsomorphisms`), that it holds at zero objects
(`ContainsZero`), and that it is closed under extensions (`IsClosedUnderExtensions`): in a short
exact sequence \(0 \to A \to B \to C \to 0\) with the property at \(A\) and \(C\), it holds at
\(B\).

## Results

- `prop_of_subobject_filtration`. Let \(C\) be an abelian category and \(P\) a property that
  holds at zero objects and is closed under isomorphisms and extensions. Let \(F\) be an object
  with a monotone chain of subobjects \(F_0 \le F_1 \le \dots \le F_m\), where \(F_0\) is zero and
  \(F_m = \top\). If \(P\) holds at each cokernel of \(F_r \to F_{r+1}\), then \(P\) holds at
  \(F\).

  *Proof.* By induction on \(r\), \(P\) holds at \(F_r\). The case \(r = 0\) uses
  `prop_of_isZero`. For the step, \(0 \to F_r \to F_{r+1} \to \operatorname{coker} \to 0\) is short
  exact. Finally \(F_m = \top \cong F\).

- `prop_of_stratification`. Let \(X\) be a scheme whose underlying space is noetherian, \(S\) a
  stratification of \(X\) (`Scheme.Stratification X`), \(F\) a module object over \(\Lambda_X\),
  and \(P\) a property of module objects over \(\Lambda_X\) as above. Assume the following
  holds for all opens \(W_0 \le W\) of \(X\) such that \(W \setminus W_0\) lies in one stratum:
  \(P\) holds at \((W.\iota)_!\) of the cokernel of the counit
  \(\iota_! \iota^* (W.\iota^* F) \to W.\iota^* F\) of the inclusion
  \(\iota : W_0 \to W\) (`X.homOfLE h`). Then \(P\) holds at \(F\).

  *Proof.* weil-conjectures' `Topology.Stratification.exists_chain_opens` gives a chain of opens
  \(\emptyset = V_0 \le V_1 \le \dots \le V_m = X\). Each difference \(V_{r+1} \setminus V_r\)
  lies in one stratum. For an open \(V\), the counit
  \(\varepsilon_V : (V.\iota)_! (V.\iota)^* F \to F\) is a monomorphism. This is the private
  weil-conjectures lemma `mono_condensed_counit` of
  `WeilConjectures.AlgebraicGeometry.ContinuousConstructibleIntegralGluing`.

  Let \(W_0 \le W\) be opens and let \(j : W \to X\) be the inclusion. Then
  \(\varepsilon_{W_0}\) factors as an isomorphism, followed by
  \(j_!\) of the counit of \(\iota : W_0 \to W\) at \(j^* F\), followed by
  \(\varepsilon_W\). This comes from weil-conjectures' `Adjunction.exists_iso_counit_app` applied
  to the composite adjunction and \((j \circ \iota)^* \cong \iota^* \circ j^*\), together
  with `Adjunction.comp_counit_app`. Hence the images of the \(\varepsilon_{V_r}\) form a
  monotone chain of subobjects of \(F\).

  The chain begins at zero: \(V_0 = \emptyset\), so \((V_0.\iota)^* F = 0\) by the private lemma
  `module_zero_of_empty`, and \((V_0.\iota)_!\) preserves zero objects. It ends at \(\top\):
  \(\varepsilon_X\) is an isomorphism because \(X.\iota\) for the open \(\top\) is an
  isomorphism (private lemma `iso_condensed_counit`). By the factorization,
  weil-conjectures' `Subobject.cokernelOfLEMkIso` and the preservation of cokernels by the left
  adjoint \((V_{r+1}.\iota)_!\), the successive quotient is isomorphic to the sheaf of the
  hypothesis for \(W_0 = V_r\), \(W = V_{r+1}\). Apply `prop_of_subobject_filtration`.

- `exists_closedImmersion_cokernel_iso`. Let \(X\) have noetherian underlying space and let
  \(W_0 \le W\) be opens of \(X\), with inclusion \(j : W \to X\). Then there is a closed
  immersion \(\kappa : Z \to W\) with the following properties.

  - The image of \(j \circ \kappa\) lies in \(W \setminus W_0\).
  - The cokernel of the counit \(\iota_! \iota^* (j^* F) \to j^* F\) of
    \(\iota : W_0 \to W\) is isomorphic to \(\kappa_* (j \circ \kappa)^* F\).

  *Proof.* The private lemma `closed_difference_data` gives the closed complement
  \(\kappa : Z \to W\) of \(W_0\) in \(W\). Its image is the complement of the image of
  \(\iota\), and its image in \(X\) lies in \(W \setminus W_0\). The inclusion \(\iota\) is
  quasi-compact because the underlying space of \(W\) is noetherian. Write \(Q\) for the
  cokernel. Its restriction \(\iota^* Q\) is zero (private lemma `open_cokernel_zero`). So the
  unit \(Q \to \kappa_* \kappa^* Q\) is an isomorphism (private lemma `supported_unit`). The
  private isomorphism `closed_cokernel_iso` gives \(\kappa^* Q \cong \kappa^* (j^* F)\).
  The latter is isomorphic to \((j \circ \kappa)^* F\) by `upperStarComp`.

- `prop_of_stratification_lowerStar`. Let \(X\) have noetherian underlying space and let \(S\),
  \(F\) and \(P\) be as in `prop_of_stratification`. For every open inclusion \(j : W \to X\)
  and every closed immersion \(\kappa : Z \to W\) whose image in \(X\) lies in a single
  stratum of \(S\), assume \(P\) holds at \(j_! \kappa_* (j \circ \kappa)^* F\). Then \(P\)
  holds at \(F\).

  *Proof.* `prop_of_stratification` and `exists_closedImmersion_cokernel_iso`, using that \(P\)
  is closed under isomorphisms.

## Lean form

The file is a `module` file. It imports
`WeilConjectures.AlgebraicGeometry.ContinuousConstructibleIntegralGluing` and
`WeilConjectures.AlgebraicGeometry.CondensedOpenClosedRecollement` with `import all`. This makes
the private lemmas named above available in the proofs. The statements of the file mention only
public declarations.

## Provenance

The proofs of `prop_of_subobject_filtration` and `prop_of_stratification` are adapted from the
private lemmas `filtration_mem` and `stratification_mem` of weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`, file
`WeilConjectures/AlgebraicGeometry/ContinuousConstructibleIntegralGluing.lean`, Copyright (c)
2026 Bin Wu, Apache License 2.0). There, the property is a triangulated subcategory of the
derived category. Here it is a property of the abelian category of module objects that holds at
zero and is closed under isomorphisms and extensions. The file carries the corresponding
modification notice. Mathematically this is the usual dévissage of a sheaf along a
stratification, through the exact sequences
\(0 \to j_! j^* F \to F \to i_* i^* F \to 0\) for an open \(j\) and its closed complement \(i\)
(the recollement situation of Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4).

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
