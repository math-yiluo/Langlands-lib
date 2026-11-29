# Quadratic radicands remaining nonsquare in the completions of a cubic field

`exists_cubicCompletion_nonsquare_open` constructs a nonempty open set in a fixed finite completion of a number field. Every element of that set remains nonsquare in each completion of a given cubic extension above the fixed place.

When all ramification indices are odd, elements near a uniformizer have odd valuation upstairs. When some ramification index is even, the degree sum shows that every residue degree above the place is one. Choose a residue element outside the image of the map `x ↦ x − x²`, which is noninjective on the finite residue field since it identifies `0` and `1`. Lift it to an integer `c`. Radicands `a` with `(1 − a)/4` in the residue class of `c` form a nonempty open set. A square root `x` of `a` would make `(1 − x)/2` an integral root of `X² − X + (1 − a)/4`. Reduction to the unchanged residue field contradicts the choice of `c`. The polynomial argument applies in residue characteristic two as well.

This realizes the local prescription in the proof of Proposition 6.14 for the cubic leaf field in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), printed p. 333.
