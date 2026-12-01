# Extensions of objects with an exact Frobenius sequence

Module `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence`. It builds on
`Langlands.CategoryTheory.IsoAlgebraInvariants` and
`Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic`, which provide, for an adjunction
`adj : L ⊣ R` between abelian categories \(C\) and \(D\), an autoequivalence \(T\) of \(D\) and an
isomorphism `e : L ⋙ T ≅ L`:

- the functor `ofCompIso e : C ⥤ IsoAlgebra T`, sending \(N\) to the pair \((L N, e_N)\);
- its right adjoint `ofCompIsoRightAdjoint e adj` and the adjunction `ofCompIsoAdjunction e adj`;
  the right adjoint sends a pair \(K = (M, \varphi)\) to the invariants of the automorphism
  `transportAut e adj K` of \(R M\) obtained from \(\varphi\) by transport along \(R\), that is,
  to the kernel of `transportAut e adj K - 𝟙`;
- the condition `TransportAutSubIdEpi e adj K` that `transportAut e adj K - 𝟙` is an
  epimorphism.

For an object \(N\) of \(C\), write \(\psi_N\) for `transportAut e adj (ofCompIso e N)`, an
automorphism of \(R L N\). The *Frobenius sequence* of \(N\) is

\[ 0 \to N \to R L N \xrightarrow{\ \psi_N - 1\ } R L N \to 0, \]

whose first map is the unit of `ofCompIsoAdjunction e adj` followed by the inclusion of the
invariants. It is exact if and only if the unit `N ⟶ ofCompIsoRightAdjoint e adj (ofCompIso e N)`
is an isomorphism (exactness at the first two terms, the target being the kernel of
\(\psi_N - 1\)) and \(\psi_N - 1\) is an epimorphism.

In the geometric case of the Library's
`Langlands.Henniart.Laumon.CondensedGeometricFiberFrobeniusSequenceStatement`, \(L = p^*\) and
\(R = p_*\) for the projection \(p\) of the geometric fibre and \(e\) is
`geometricFiberProjLowerStarFrobeniusIso`; the three conditions of that statement are the three
conditions of `frobeniusSequence` below.

## Acyclicity under extensions

Acyclicity is weil-conjectures' `Functor.rightAcyclic`: \(R^q F A = 0\) for all \(q > 0\), for the
classical right derived functors `F.rightDerived q` computed with injective resolutions.

- `CategoryTheory.ShortComplex.ShortExact.rightAcyclic_X₂`: for an additive functor
  \(F : C \to D\) between abelian categories, \(C\) with injective resolutions, and a short exact
  sequence \(0 \to X_1 \to X_2 \to X_3 \to 0\) with \(X_1\) and \(X_3\) acyclic for \(F\), the
  object \(X_2\) is acyclic for \(F\). *Proof.* For each \(q > 0\) the sequence
  \(R^q F X_1 \to R^q F X_2 \to R^q F X_3\) is exact
  (`Langlands.Cohomology.DerivedPlus.rightDerived_exact₂`, used with Mathlib's standard derived
  categories `HasDerivedCategory.standard`), and its outer terms are zero.
- The instance `F.rightAcyclic.IsClosedUnderExtensions` records this.

## The snake lemma for `aut - 𝟙`

- `CategoryTheory.ShortComplex.ShortExact.epi_of_epi_of_comm`: let
  \(0 \to X_1 \xrightarrow{f} X_2 \xrightarrow{g} X_3 \to 0\) be short exact in an abelian
  category, with endomorphisms \(a_i\) of \(X_i\) such that \(f a_1 = a_2 f\) and
  \(g a_2 = a_3 g\) (in Lean `S.f ≫ a₂ = a₁ ≫ S.f` and `S.g ≫ a₃ = a₂ ≫ S.g`). If \(a_1\) and
  \(a_3\) are epimorphisms, so is \(a_2\). This is the segment
  \(\operatorname{coker} a_1 \to \operatorname{coker} a_2 \to \operatorname{coker} a_3\) of the
  snake lemma. *Proof.* A diagram chase with Mathlib's refinements
  (`Mathlib.CategoryTheory.Abelian.Refinements`). Given a section \(y\) of \(X_2\), after
  refinement \(g y = a_3 z_3\) and \(z_3 = g z_2\). Then \(y - a_2 z_2\) is killed by \(g\), so
  after refinement it equals \(f w_1\), and \(w_1 = a_1 v_1\). Hence
  \(y = a_2(z_2 + f v_1)\) after refinement.
- `Langlands.IsoAlgebra.epi_aut_sub_id_X₂`: in a short exact sequence
  \(0 \to K_1 \to K_2 \to K_3 \to 0\) in `IsoAlgebra (𝟭 C)`, if `aut K₁ - 𝟙` and `aut K₃ - 𝟙`
  are epimorphisms, so is `aut K₂ - 𝟙`. This is `epi_of_epi_of_comm` applied to the underlying
  short exact sequence (`shortExact_underlying`) and the endomorphisms `aut Kᵢ - 𝟙`, which
  commute with morphisms of pairs (`comm_aut_sub_id`).
- `Langlands.IsoAlgebra.epi_aut_sub_id_of_iso`: the same property transported along an
  isomorphism \(K \cong K'\), since `aut K' - 𝟙` is conjugate to `aut K - 𝟙` by the underlying
  isomorphism.

## The property `frobeniusSequence`

Namespace `Langlands.IsoAlgebra`. Let \(C\), \(D\) be abelian, `adj : L ⊣ R`, \(T\) an additive
autoequivalence of \(D\), `e : L ⋙ T ≅ L`, \(R\) additive and \(D\) with injective resolutions.

- The instance `(ofCompIso e).Additive`, for \(L\) additive, from the additivity of \(L\) and of
  the forgetful functor of `IsoAlgebra T`.
- `frobeniusSequence e adj : ObjectProperty C` holds at \(N\) when
  1. the unit of `ofCompIsoAdjunction e adj` is an isomorphism at \(N\)
     (`Langlands.Adjunction.unitIsoLocus (ofCompIsoAdjunction e adj) N`),
  2. `TransportAutSubIdEpi e adj ((ofCompIso e).obj N)`, that is \(\psi_N - 1\) is an
     epimorphism, and
  3. \(L N\) is acyclic for \(R\) (`R.rightAcyclic (L.obj N)`).

  So it says that the Frobenius sequence of \(N\) is exact and that \(L N\) is \(R\)-acyclic.
  `frobeniusSequence_iff` unfolds the definition.
- The instance `(frobeniusSequence e adj).IsClosedUnderIsomorphisms`. Condition 1 by
  `unitIsoLocus`'s instance, condition 3 by that of `R.rightAcyclic`, condition 2 by
  `epi_aut_sub_id_of_iso` applied to the image of the isomorphism under `ofCompIso e` and the
  transport `IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))`.
- `frobeniusSequence_of_isZero` and the instance `ContainsZero`: a zero object has an exact
  Frobenius sequence. Its images under `L`, `R` and `ofCompIso e ⋙ ofCompIsoRightAdjoint e adj`
  are zero (all these functors are additive; \(L\) as a left adjoint of the additive \(R\)), so
  the unit is a morphism between zero objects, \(\psi_N - 1\) has zero target, and zero objects
  are acyclic.

## Extensions

Assume moreover that \(L\) preserves finite limits (it preserves finite colimits as a left
adjoint, so it is exact).

- `frobeniusSequence_X₂`: for a short exact sequence \(0 \to N_1 \to N_2 \to N_3 \to 0\) in \(C\)
  with `frobeniusSequence e adj` at \(N_1\) and \(N_3\), it holds at \(N_2\); the instance
  `(frobeniusSequence e adj).IsClosedUnderExtensions` records this. *Proof.*
  1. \(0 \to L N_1 \to L N_2 \to L N_3 \to 0\) is short exact (\(L\) is exact), so \(L N_2\) is
     \(R\)-acyclic by `rightAcyclic_X₂`.
  2. Since \(L N_1\) is \(R\)-acyclic, \(0 \to R L N_1 \to R L N_2 \to R L N_3 \to 0\) is short
     exact (weil-conjectures' `ShortComplex.ShortExact.map_of_rightAcyclic`). It underlies the
     image \(S'\) of the sequence under `ofCompIso e` followed by the transport to
     `IsoAlgebra (𝟭 C)`, whose automorphisms are the \(\psi_{N_i}\); so \(S'\) is short exact
     (`shortExact_of_shortExact_map_forget`), and `epi_aut_sub_id_X₂` gives condition 2 at
     \(N_2\).
  3. The invariants of \(S'\) form a short exact sequence: left exactness of the invariants (a
     right adjoint, `trivialInvariantsAdjunction`) gives exactness and the monomorphism, and
     `epi_invariants_map_g` (which uses that \(\psi_{N_1} - 1\) is an epimorphism) the
     epimorphism. The units at \(N_1, N_2, N_3\) form a morphism from the sequence of the
     \(N_i\) to this sequence of invariants, invertible at the ends; Mathlib's
     `ShortComplex.isIso₂_of_shortExact_of_isIso₁₃` (a form of the five lemma) makes it
     invertible at \(N_2\), which is condition 1.

## Provenance

The property `frobeniusSequence` is the formulation in arbitrary abelian categories of the three
conditions of the Library's `CondensedGeometricFiberFrobeniusSequenceStatement`; the
background on invariants of an automorphism (the computation of the cohomology of
\(\widehat{\mathbb Z}\) by invariants and coinvariants of a generator) is recalled in the
Markdown of `Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic`. The closure properties are
standard homological algebra (the long exact sequence of right derived functors, the snake
lemma and the five lemma); they allow a dévissage of that statement along short exact
sequences.
