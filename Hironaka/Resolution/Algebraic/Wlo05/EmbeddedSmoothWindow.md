# The loop through a smooth window

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedSmoothWindow`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`SmoothWindow T C j` says that all boundary ideals pull back to the unit ideal on `W` and that the working ideal is either unit there or equals the restriction of a unique member meeting the window, integral before restriction and smooth on the window. For a quasi-compact open immersion, `exists_eraseEmpty_pullback_eq_cons_of_smoothWindow` removes the empty boundary members and applies the first-center theorem to the restricted mark-one run when the ideal is not unit. `smoothWindow_round_one` uses the position of the first nonempty pulled-back center to show that the distinguished member is absorbed and every center before its first absorption misses the window.

`smoothWindow_isolated` lifts the window through the retained prefix, which is an isomorphism over it. If stopped before the member's absorption, the ideal still agrees there with its strict transform; if stopped at its absorption, the colon makes the restricted ideal unit. In both cases the lifted window has the required boundary and component conditions. `centersMiss_bedAux_of_smoothWindow` proves that no centre of the loop `bedAux` has a point over a smooth window, by strong induction on the number of members: if the ideal is the unit ideal on the window, every centre lies over the support of the ideal and so misses it; otherwise the prefix kept by the loop misses the window and the induction applies to the lifted window in the tail. `centersMiss_BED_of_smoothWindow` specializes this to `BED` and the original component set; the conclusion does not require the point to lie on a strict transform of the subscheme.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedSmoothWindow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
