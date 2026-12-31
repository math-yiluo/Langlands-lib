# The spherical subgroup and lengths along a dominant chamber

These are consequences of the apartment definitions in `FacetIwahoriHecke` for the Bernstein module of `FacetHeckeRealization`. The multiplication convention is composition with the right factor acting first.

For `Transport.finite_spherical`, choose an absolute Weyl element realizing the linear part of each motion fixing the special position `v₀`. This choice is injective. On positions the linear part determines the motion because the image of `v₀` is fixed, and every motion is the identity off the positions. Finiteness now follows from `finite_leviWeyl`. Applying `Chart.Realizes.translation_mul_spherical` to the inverse motion and inverting the two factors gives `spherical_mul_translation`, with the translation on the right as in the generators of `bernsteinIdeal`.

For the two length identities assume a chart realization, an adapted alcove and the existence of lifts of all motions. The lifts transport walls and only finitely many walls separate two positions. `Transport.length_mul_of_disjoint` reduces additivity for `m n` to disjointness of the walls separating `m⁻¹ c₀` from `c₀` and those separating `c₀` from `n c₀`.

On every root a dominant translation has the weak sign of the displacement `c₀ − v₀`. For a negative value apply dominance to the opposite root. For zero use adaptedness and the fact that a motion's displacement is a rational direction. Thus for two dominant translations each root is monotone along the three endpoints and cannot cross a level twice. This proves `length_dominant_mul`.

If `m` fixes `v₀`, a wall separating `m⁻¹ c₀` and `c₀` meets one of the two segments from `v₀` to those points. The closure condition, transported by `m` for the first segment, shows that this wall contains `v₀`. A dominant translation of `c₀` crosses no wall through `v₀`, by the same sign calculation. This proves `length_spherical_mul`.
