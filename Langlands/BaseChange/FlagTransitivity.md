# Transitivity on flags of prescribed dimensions

The parabolic count in Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, V 7–8
(printed pp. 872–873), can be expressed using invariant flags.
This uses transitivity of the general linear group on all flags
with the same dimensions.

`flagTransitivity` proves the transitivity statement for finite
flags over any field. Induct on the number of flag steps. View
the preceding steps as subspaces of the last step and match them
by the induction hypothesis. The complements of the two last
steps have equal dimension by the direct sum formula, so extending
over an equivalence of the complements gives the required map.
