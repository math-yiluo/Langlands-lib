# Centralizers in the complete families

`RootFamilyCentralizersStatement` concerns the two operations in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 160–163, (5)–(8) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). Fix an `EllipticRootFamily` and its `Geometry`. The acting group is finite. `ambient` retains the family’s nonstandard diagram before Levi restriction at each lift.

For each lift and each barred Levi, keep the second roots whose coroot images vanish on the space of the Levi. The statement identifies the following sets.

* After applying the second cover map and restricting characters to the ordinary induced torus at the projected parameter, the retained coroots give exactly the coroots of the induced group (`ProjectedRoots`).
* Under the root matching in the ambient table, the roots of the forward epsilon Levi have image exactly the retained second roots.

The statement also gives `NonstandardCentralizers` for the original centre geometry with the same real coordinate map $r$, the same diagrams, the defining barred coroot sets and the defining first coroot images. In particular this includes the reverse map by centralization in the full barred system and the fixed-centre equation for the projected parameter. Finally it gives `LeviCentralizerSpaces` with subsystem the full image of the second coroots for each lift. All of these assertions apply before either ellipticity test.
