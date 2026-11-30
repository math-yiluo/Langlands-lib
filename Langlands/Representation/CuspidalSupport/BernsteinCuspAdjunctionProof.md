# Renard VI.7.2, second Lemma: the functors `R ⊣ I`, proof

`Langlands.CuspidalSupport.bernsteinCuspAdjunction` proves exactly
`Langlands.CuspidalSupport.BernsteinCuspAdjunctionStatement.{uF, uV}` (module
`Langlands.Representation.CuspidalSupport.BernsteinCuspAdjunctionStatement`).
[Statement](BernsteinCuspAdjunctionStatement.md)

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, VI.7.2, second Lemma and its proof, printed pp.182–183 /
PDF pp.188–189, and VI.3.5, printed pp.146–147 / PDF pp.152–153; registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

For every nonarchimedean local field `F`, every group scheme `G` over `F` with
an actual standard family `family : BernsteinStandardFamily i ν` (connected
reductive, with a maximal split torus and a generic cocharacter), with `G(F)`
locally compact and a nonarchimedean group in its point topology, and with all
representation carriers in `Type (max uF uV)`:

1. for every finite set `J` of simple roots, the inclusion of the cuspidal
   representations `M(M_J)_sc` of the literal standard Levi subgroup `M_J(F)`
   into all smooth representations `M(M_J)` has a left adjoint `sc J`;
2. for every family `sc` of such left adjoints, with
   `R = Functor.pi' fun J => jac J ⋙ sc J` (normalized Jacquet module along
   `P_J`, then cuspidal part) and `I` the coproduct of the normalized inductions
   `i_{P_J}^G`:
   - (i) `R ⊣ I`;
   - (ii) `R` is faithful, sends short exact sequences to componentwise short
     exact sequences and representations of finite type to families of
     representations of finite type; `I` is faithful and sends componentwise
     short exact sequences to short exact sequences;
   - (iii) for every adjunction `R ⊣ I`, every unit morphism `V → IR(V)` is
     injective.

The theorem has no hypotheses beyond those of the statement. The field universe
`uF` and the universe `uV` are independent; the theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## The implemented proof

The proof is one application of two published theorems:

- `rationalWholeCuspidalCategoryDecomposition` (module
  `RationalWholeCuspidalDecompositionProof`) proves Renard VI.3.5,
  `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uW}`, the
  decomposition `M(G) = M(G)_sc × M(G)_ind` of the smooth category of a
  connected reductive group over a nonarchimedean local field (with the premises
  that statement lists), at every carrier universe `uW`. It is used at
  `uW = max uF uV`.
- `bernsteinCuspAdjunction_of_wholeDecomposition` (module
  `BernsteinCuspAdjunctionAssembly`) derives
  `BernsteinCuspAdjunctionStatement.{uF, uV}` from
  `RationalWholeCuspidalCategoryDecompositionStatement.{uF, max uF uV}`.

The reduction runs as follows; its Markdown gives the details.

- VI.3.5, applied to the represented standard Levi scheme of `M_J` and transported
  to the literal Levi subgroup (`hasSplitting_cusp_of_wholeDecomposition`, through
  `hasLeviCuspidalRemainderSplitting_of_wholeStatement` in
  `RationalLeviSplittingFromWhole`), splits every smooth representation of `M_J`
  into a cuspidal summand and a summand without nonzero cuspidal subquotient.
- With these splittings the cuspidal property of `M_J` is split Serre
  (`BernsteinCuspLeftAdjoint.isSplitSerre_cusp`), so the inclusion has a left
  adjoint (`SplitReflector.exists_leftAdjoint`); this is clause 1.
- Clause (i) is `bernsteinCuspAdjunction_of_reflectors` (module
  `BernsteinCuspAdjunction`): normalized first adjointness `r_{P_J}^G ⊣ i_{P_J}^G`
  composed with `sc J ⊣ ι`, assembled over the finite index set through the
  identification of the finite coproduct with the product in the abelian category
  of smooth representations.
- The assertions on `R` in clause (ii) are `bernsteinR_faithful`,
  `bernsteinR_map_isShortExact` and `bernsteinR_obj_finite`, and clause (iii) is
  `bernsteinR_unit_injective` (module `BernsteinCuspLeftAdjoint`). The assertions
  on `I` are `bernsteinInductionFunctor_faithful` and
  `bernsteinInductionFunctor_map_isShortExact` (module
  `BernsteinCuspFunctorProperties`).

## Imports

The module imports `Langlands.Representation.CuspidalSupport.BernsteinCuspAdjunctionAssembly`
and `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`.
