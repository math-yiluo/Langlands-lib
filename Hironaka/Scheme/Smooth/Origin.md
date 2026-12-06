# The image point of a coordinate system, and its stalks

Module `Hironaka.Scheme.Smooth.Origin`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The origin of affine n-space over a field k is the only prime of k[t_0, …, t_{n−1}] containing every coordinate t_i (`eq_origin_iff_forall_X_mem`). In `origin_asIdeal_le_of_forall_X_mem`, any ideal containing the t_i contains the kernel of evaluation at zero, since a polynomial without constant term lies in (t_0, …, t_{n−1}); maximality of that kernel gives uniqueness among primes.

For sections v_0, …, v_{n−1} over an affine open U, `toAffineSpace_base_apply` says that the coordinate morphism sends a point x of U to the contraction of its prime along polynomial evaluation at v. So t_i lies in the image prime iff the germ of v_i at x lies in 𝔪_x (`X_mem_toAffineSpace_base_iff`), and `toAffineSpace_base_eq_origin_iff` says that x goes to the origin iff all germs of the v_i at x lie in 𝔪_x. By `toAffineSpace_base_eq`, two such lists both vanishing at x send x to the same point; nothing is said about the two morphisms elsewhere.

For an étale morphism g : Y → Z and y in Y, `map_maximalIdeal_stalkMap_of_etale` gives 𝔪_{g(y)}𝒪_{Y,y} = 𝔪_y: the stalk map is a local homomorphism, essentially of finite type and formally unramified, and Mathlib's criterion for such maps applies ([Sta, Tag 00UW]).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/Origin.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
