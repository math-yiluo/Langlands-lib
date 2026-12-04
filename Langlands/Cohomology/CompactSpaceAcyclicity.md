# Ordinary cohomology of `c`-soft sheaves on compact Hausdorff spaces

On a compact space every global section of a presheaf of modules has compact support, because
its support is closed (`Langlands.Sheaf.CompactSupport.isClosed_support`).
`compactSupport_submodule_eq_top` records this, so the inclusion of compactly supported sections
into global sections is an isomorphism of functors (`isIso_compactSupport_inclusion`). Its
right-derived transformations are therefore isomorphisms (`isIso_forgetSupport`, proved from
`NatTrans.rightDerived_comp` and `NatTrans.rightDerived_id`), and `compactOrdinaryIso` identifies
compactly supported cohomology with ordinary cohomology on a compact space.

Combined with the Library's `cSoftAcyclicity` (compactly supported cohomology of a `c`-soft sheaf
on a locally compact Hausdorff space vanishes in positive degrees), this gives
`isZero_ordinaryCohomology_of_isCSoft`: on a compact Hausdorff space a `c`-soft module sheaf has
no ordinary cohomology in positive degrees. With `isCSoft_of_isFlasque` the same holds for
flasque sheaves (`isZero_ordinaryCohomology_of_isFlasque`).
