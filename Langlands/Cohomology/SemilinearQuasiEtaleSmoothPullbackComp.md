# Identity and composition laws for pullback maps on smooth semilinear quasi-étale cohomology

This module proves that the pullback maps `smoothCohomologyPullback` of
`SemilinearQuasiEtaleSmoothPullback` are compatible with identities and
composites of arrows. These laws are needed to assemble the pullback maps
along the level maps of a tower into a diagram.

## Setting

- `f : X ⟶ Y` and `g : Y ⟶ Z` are arrows of `SpaceOverField.{u, v}` with
  `hf : QuasiEtaleTransfer f` and `hg : QuasiEtaleTransfer g` (module
  `VaryingFieldQuasiEtalePostcompose`).
- `G : Type z` is a group acting on `X`, `Y`, `Z` through `ρX`, `ρY`, `ρZ`.
  `hρf`, `hρg` and `hρfg` state that `f`, `g` and `f ≫ g` are equivariant.
  `hρid` states the same for `𝟙 X`; it holds trivially but is taken as a
  hypothesis, so the statements apply to any proof of it.
- `R : Type (max (u + 1) (v + 1) z w)` is a commutative ring and `M` is
  `ModuleCat R`.
- For the smooth statements, `G` is a topological group. For the cohomology
  statements, the lift systems `semilinearCompactLiftSystem ρX`, `ρY`, `ρZ` have
  `HasFiniteEquivariantRefinements` for the twisted topologies, as in
  `SemilinearQuasiEtaleSmoothPullback`.

## Transfer and twisted postcomposition

`QuasiEtaleTransfer.trans hf hg` proves `QuasiEtaleTransfer (f ≫ g)`. A test
arrow composed with `f ≫ g` is the test arrow composed with `f` and then with
`g`, after reassociation. `QuasiEtaleTransfer.id X` proves
`QuasiEtaleTransfer (𝟙 X)`.

`twistedQuasiEtalePostcompose_map_twist` and
`twistedQuasiEtalePostcompose_map_left` state that twisted postcomposition
keeps the twist and the underlying arrow of a twisted arrow. Both hold by `rfl`.

The test objects `(twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg).obj U`
and `(twistedQuasiEtalePostcompose hg ρY ρZ hρg).obj
((twistedQuasiEtalePostcompose hf ρX ρY hρf).obj U)` have the same source as
`U`. Their structure arrows to `Z` are `U.hom ≫ (f ≫ g)` and
`(U.hom ≫ f) ≫ g`. `twistedQuasiEtalePostcomposeCompHom` and
`twistedQuasiEtalePostcomposeCompInv` are the twisted arrows between them with
trivial twist and identity underlying arrow, built with `TwistedOver.homMk`.
The `_twist` and `_left` lemmas record these data. They give the isomorphism
`twistedQuasiEtalePostcomposeCompIsoApp`, which is natural
(`twistedQuasiEtalePostcomposeCompHom_naturality`), and hence the natural
isomorphism of functors

`twistedQuasiEtalePostcomposeCompIso : twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg ≅ twistedQuasiEtalePostcompose hf ρX ρY hρf ⋙ twistedQuasiEtalePostcompose hg ρY ρZ hρg`.

In the same way `twistedQuasiEtalePostcomposeIdHom`,
`twistedQuasiEtalePostcomposeIdInv`, `twistedQuasiEtalePostcomposeIdIsoApp` and
`twistedQuasiEtalePostcomposeIdHom_naturality` give
`twistedQuasiEtalePostcomposeIdIso : twistedQuasiEtalePostcompose
(QuasiEtaleTransfer.id X) ρX ρX hρid ≅ 𝟭 _`. Here the structure arrows are
`U.hom ≫ 𝟙 X` and `U.hom`.

## Sheaf pullbacks and global sections

`sheafPullbackCompIso` is the natural isomorphism from `sheafPullback` along
`f ≫ g` to `sheafPullback` along `g` followed by `sheafPullback` along `f`. At a
sheaf `F` it whiskers the opposite of `twistedQuasiEtalePostcomposeCompIso`
with `F`. Its component at a test object `U` is `F` applied to the opposite of
`twistedQuasiEtalePostcomposeCompInv U`, by `rfl`
(`sheafPullbackCompIso_hom_app_hom_app`). Naturality in `F` is naturality of
morphisms of presheaves. `sheafPullbackIdIso` is the corresponding isomorphism
from `sheafPullback` along `𝟙 X` to the identity functor.
`gSheafPullbackCompIso` and `gSheafPullbackIdIso` are the same isomorphisms on
the full subcategories of smooth `G`-sheaves.

`compInv_base_comp_basePullbackHom` states that the reassociation arrow at the
base object of `X`, followed by `basePullbackHom` for `f ≫ g`, equals the image
of `basePullbackHom` for `f` under twisted postcomposition with `g`, followed by
`basePullbackHom` for `g`. Both sides have trivial twist and underlying arrow
`f ≫ g`. `idInv_base_comp_basePullbackHom` states that the unitor arrow at the
base followed by `basePullbackHom` for `𝟙 X` is the identity.

`globalSectionsRepPullback_comp` states that `globalSectionsRepPullback` along
`f ≫ g`, followed by `sheafGlobalSectionsRep` applied to
`sheafPullbackCompIso`, equals `globalSectionsRepPullback` along `g` followed
by `globalSectionsRepPullback` along `f` on pullbacks along `g`. On a section
both sides are `F` applied to a composite of base arrows, and the previous
lemma identifies the composites. `globalSectionsRepPullback_id` states that
`globalSectionsRepPullback` along `𝟙 X`, followed by `sheafGlobalSectionsRep`
applied to `sheafPullbackIdIso`, is the inverse left unitor, whose components
are identities. `smoothGlobalSectionsPullback_comp` and
`smoothGlobalSectionsPullback_id` apply `SmoothRep.smoothPartFunctor` to these
identities. `exactGlobalSectionsPullback_comp` and
`exactGlobalSectionsPullback_id` restrict them to smooth `G`-sheaves.

## The laws on smooth cohomology

`smoothCohomologyPullback_comp R hf hg ρX ρY ρZ hρf hρg hρfg q`:

`smoothCohomologyPullback` along `f ≫ g` in degree `q`, followed by
`smoothCohomology ρX R q` applied to `gSheafPullbackCompIso`, equals
`smoothCohomologyPullback` along `g` followed by `smoothCohomologyPullback`
along `f` on pullbacks along `g`.

`smoothCohomologyPullback_id R ρX hρid q`:

`smoothCohomologyPullback` along `𝟙 X`, followed by `smoothCohomology ρX R q`
applied to `gSheafPullbackIdIso`, is the inverse left unitor of
`smoothCohomology ρX R q`, whose components are identities.

`smoothCohomologyPullback` is by definition
`ExactBaseChange.exactPullbackNatTrans` of `exactGlobalSectionsPullback`. The
proofs apply `exactPullbackNatTrans_comp_whiskerRight` to transport along the
pullback isomorphisms. Then `exactGlobalSectionsPullback_comp` (respectively
`_id`) rewrites the transported transformation, and `exactPullbackNatTrans_comp`
(respectively `exactPullbackNatTrans_id`) of the module
`ExactBaseChange.PullbackFunctoriality` finishes the proof. The abelian
structures, enough injectives and sheafification used are those of
`SemilinearQuasiEtaleSmoothPullback`. They are rebuilt here by private
declarations with the same definitions.

## Sources

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.2, pp. 3–5. A morphism of spaces with
operators induces an inverse image functor on sheaves, and the groups
\(H^q(X\{G\}, F)\) are the right derived functors of \(\Gamma_{X\{G\}}\). The
transitivity of inverse images and of the induced maps on cohomology is the
standard functoriality of derived functors. This module proves the
corresponding laws for the maps `smoothCohomologyPullback` on the model's smooth
cohomology, as described above. It does not identify the model's groups or maps
with Berkovich's. The section "The model and the groups of the source" of
`SemilinearQuasiEtaleGlobalComparison.Statement` describes the sheaf and
section comparison such an identification would require. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
