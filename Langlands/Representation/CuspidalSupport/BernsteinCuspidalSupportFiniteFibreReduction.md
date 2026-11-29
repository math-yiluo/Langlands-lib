# Renard VI.7.1, Proposition, from finite length of cuspidal induction

This module proves the surjectivity half of Renard's Proposition VI.7.1 (David Renard,
*Représentations des groupes réductifs p-adiques*, French version dated 9 July 2026, VI.7.1,
printed p.180 / PDF p.186) unconditionally, and reduces the finite-fibre half to the existence
of composition series of the inductions of cuspidal data. Its main theorem is conditional:

* `Langlands.CuspidalSupport.bernsteinCuspidalSupportFiniteFibre_of_inductionBounds` has type
  `BernsteinSupercuspidalInductionBoundsStatement.{uF, max uF uV} →
  BernsteinCuspidalSupportFiniteFibreStatement.{uF, uV}`.

This module does not prove `BernsteinCuspidalSupportFiniteFibreStatement` without that
hypothesis; the module `BernsteinCuspidalSupportFiniteFibreProof` applies the theorem to the
Library's proof `bernsteinSupercuspidalInductionBounds` of the hypothesis. Only the first
conjunct of the bounds statement (Renard VI.5.4: `i_P^G(ρ)` has a composition series of length
at most `l(M)`) is used, and only for the existence of some composition series. The numerical
bound and the intertwining bound are not used. The universe `max uF uV` is the carrier universe
of the cuspidal data `BernsteinCuspidalDatum.{uF, max uF uV}` quantified in the target
statement.

## Route

Renard proves finite fibres with Frobenius reciprocity: an irreducible `π` with cuspidal support
`(M, ρ)` embeds into `i_P^G(ρ)`, which has finite length by Lemma VI.6.2 (printed p.178 /
PDF p.184). The statement `BernsteinCuspidalSupportFiniteFibreStatement` is phrased
differently: `π` is an irreducible subquotient (`IsBernsteinCuspidalSupport b π`) of the
induction of some datum `b` associated to `a` (`AreBernsteinCuspidalDataAssociated a b`). The
proof here therefore does not use Frobenius reciprocity. It also does not need the Lemma of
VI.7.1 (that the cuspidal support of an irreducible representation is well defined up to
association), because the statement quantifies over the data directly. It shows two finiteness
facts and combines them.

1. Up to isomorphism, only finitely many inductions `i(b)` occur among the data `b` associated
   to `a`.
2. A representation with a composition series has only finitely many irreducible subquotients
   up to isomorphism.

Fact 1 is proved from the finiteness of normalizer representatives of a Levi
(`IsSplitComponent.exists_finite_normalizer_representatives`) and the finiteness of the set of
standard Levis. It does not use the second part of Renard VI.5.4 (printed pp.173–174 /
PDF pp.179–180): for two irreducible supercuspidal data, association is equivalent to the
equivalence of the Jordan–Hölder series of their inductions, which is weaker than an
isomorphism of the inductions. Fact 2 is applied to each of the finitely many inductions of
Fact 1, so the reduction needs a composition series of each of them; the first part of VI.5.4
(finite length) supplies it.

## Declarations

### Subquotients of a representation of finite length (namespace `Langlands.SmoothRep`)

* `exists_irreducibleSubquotient_representatives`: let `s` be a composition series of
  `Rep.of A.representation` with simple factors. Then finitely many representations `π₀ t`,
  `t : Fin n`, represent every irreducible subquotient of `A` up to isomorphism.
  Proof: by `simpleSubquotientFactor`, an irreducible subquotient is equivalent to some graded
  factor `j` of `s`. For each `j`, a smooth representation equivalent to that factor is chosen
  when one exists, and `A` otherwise. `SmoothRep.mkIso` turns the composed equivalence into an
  isomorphism.
* `exists_irreducibleSubquotient_representatives_of_hasFiniteLength`: the same statement for
  `A.HasFiniteLength`. The composition series comes from
  `MultiplicityAdditivityProof.exists_series`.

### Generic finiteness lemmas (namespace `Langlands.CuspidalSupport.FibreReduction`)

* `exists_fin_cover`: finitely many finite lists, indexed by a finite type, combine into one
  finite list (indexed through `Fintype.equivFin` of the sigma type).
* `iso_hom_eq_of_point_eq`: let `c, c'` be conjugacies (`RationalLeviConjugacy`) from
  `j : H ⟶ G` to a monomorphism `k : K ⟶ G` with `c.point = c'.point * j(m)`. Then
  `c.iso.hom = (H.innerIso m).hom ≫ c'.iso.hom`. The proof cancels `k`, using
  `G.innerIso_mul_hom` and `GroupScheme.innerIso_hom_comp`.
* `exists_pullback_symm_representatives`: suppose finitely many points `g t` of `G(F)`
  represent, modulo `j(H(F))` on the right, every `w` whose inner automorphism normalizes `j`.
  Then the transports `rationalIsoPullback c.iso.symm A` of a representation `A` of `H(F)`,
  over all conjugacies `c` from `j` to `k`, fall into finitely many isomorphism classes.
  Proof: fix one conjugacy `c₀`. The composite `c.trans c₀.symm` is a self-conjugacy of `j`
  with point `c₀.point⁻¹ * c.point`, so this point equals `g t * j(m)` for some `t` and `m`.
  For each `t`, choose one conjugacy `c'` of class `t`. Then
  `c.point = c'.point * j(m'⁻¹ m)`, so `c.iso` and `c'.iso` differ by the inner automorphism of
  `m'⁻¹ m` (previous lemma). On rational points the two inverse transports then differ by
  conjugation by `(m'⁻¹ m)⁻¹`. `ComponentWeyl.pullback_iso_of_conj` (module
  `BernsteinComponentWeylGroup`) turns this into an isomorphism of the transported
  representations.
* `exists_pullback_symm_classes`: the same result as a class function. Conjugacies with the
  same class have isomorphic inverse transports of `A`.
* `nonempty_iso_of_pullback_symm`: suppose `A ≅ ρ^{e₁}` and `A ≅ ρ'^{e₂}` along isomorphisms
  `e₁, e₂ : H ≅ K`, and the inverse transports of `A` along `e₁` and `e₂` are isomorphic. Then
  `ρ ≅ ρ'`. Proof: transport the two isomorphisms back and cancel with
  `rationalIsoPullbackCancelIso`.

### The standard family (namespace `Langlands.CuspidalSupport`)

The section has the variables of the target statement: a standard family `family` for
`i : T ⟶ G` and `ν`, with the point topology `pointTopology` on `G(F)`. The section's local
instances supply the affineness, finite type and canonical topology of the standard Levis.

* `exists_isBernsteinCuspidalSupport` (surjectivity): every datum `a` is the cuspidal support of
  some irreducible `π`. The induction of `a` is nontrivial by `nontrivial_bernsteinInduction`
  (module `BernsteinCenterFunctionsBasics`), and
  `SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient` gives an irreducible
  subquotient of it. This half needs no finite length.
* `exists_normalizer_representatives`: finitely many normalizer representatives for the
  self-conjugacies of a standard Levi `M_I`. This specializes
  `IsSplitComponent.exists_finite_normalizer_representatives` to the closed subgroup
  `Standard.leviHom`. The torus-centralizer comparison comes from `standardCocharacter`, the
  representation of the Levi as a dynamic centralizer, and
  `torusCentralizer_comp_eq_of_dynamicCentralizer`. Connected reductivity of the Levi comes
  from `standardLeviScheme_isConnectedReductive` with `dynamicCentralizerReductive`.
* `nonempty_bernsteinInduction_iso_of_class`: let `b, b'` be data on the same Levi, each
  associated to `a` through conjugacies `c, c'` of the same class. Then their inductions are
  isomorphic. Proof: `ρ_b ≅ ρ_{b'}` by `nonempty_iso_of_pullback_symm`, then apply the
  normalized induction functor to the corresponding isomorphism of the literal Levi
  representations.
* `exists_associated_induction_representatives`: finitely many data `β t` represent, up to
  isomorphism of inductions, every datum `b` associated to `a`. Proof: there are finitely many
  standard Levis (`family.finiteSimpleRoots`). For each Levi, the classes of conjugacies from
  `M_a` form a finite set. For each class, choose one associated datum on that Levi with a
  conjugacy of that class. `exists_fin_cover` combines the lists.
* `finiteFibre_of_compositionSeries`: suppose the induction of every datum has a composition
  series with simple factors. Then the finite-fibre clause holds for `a`. Proof: let `π` have
  cuspidal support `b` associated to `a`. Then `π` is an irreducible subquotient of
  `i(b) ≅ i(β t)` (`SmoothRep.IsSubquotient.of_iso_right`). Each `i(β t)` has finitely many
  irreducible subquotients up to isomorphism. `exists_fin_cover` combines the lists.
* `bernsteinCuspidalSupportFiniteFibre_of_inductionBounds`: the conditional theorem above.
  Surjectivity is `exists_isBernsteinCuspidalSupport`. For finite fibres, the first conjunct of
  the bounds statement gives `HasCompositionLengthAtMost`, which unfolds to a composition series
  with simple factors, and `finiteFibre_of_compositionSeries` applies.
