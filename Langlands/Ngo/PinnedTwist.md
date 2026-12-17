# Descent of the Kostant pair for pinned actions

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11,
descends the Chevalley morphism and the section (1.3.4) along the torsor
of outer frames. Here the group acting on a split pinning may act through
based automorphisms of a separately specified root datum. An equivalence
$e$ identifies the root datum of the pinning with that datum.

For automorphisms $d,a$ intertwined by $e$ on characters,
`toralBaseIso_natural` intertwines the corresponding actions on the two
quotients. The proof checks the identity with inverse automorphisms on
linear generators of the symmetric algebra, restricts it to invariant
functions, and takes relative spectra. `toralBaseIso_inv_natural` gives
the reverse square by cancellation. These two results work over any
commutative ring.

`pinnedDatumAction` conjugates the given action by $e$. Preservation of
the transported simple roots makes this an action by based automorphisms,
so `pinnedGroupAction` lifts it to the split group. Over a field in good
characteristic, `ToralTwist.pinnedPair` takes the split characteristic map
and Kostant section with their defining properties, a toral twist, the
twisted group, and relative Lie scheme models. It returns a
`ToralTwist.KostantPair` for these twists. Its two morphisms agree with
the split ones in each frame and their composite on the quotient is the
identity by `ToralTwist.KostantPair.section_comp`.

The construction factors through `ToralTwist.pinnedPairOfLift`. This
uses the two naturality squares to transport `IsCharacteristicMap.pinned`
and `IsKostantSection.pinned` along $e$, then applies
`ToralTwist.descendKostant`. The same proof applies to the Chevalley
realization of a based datum in `PinnedForm.kostantPair`, since the
specific lift `splitOuterEquiv` acts by this conjugation on characters.
For given twists and relative Lie models, `ToralTwist.exists_pinnedPair`
deduces existence of split maps with a descended pair from
`ChevalleyRestrictionStatement` and `KostantSectionStatement`.
